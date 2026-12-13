namespace Hash

private def k : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2]

private def rr (x n : UInt32) := (x >>> n) ||| (x <<< (32-n))

private def compress (h : Array UInt32) (block : Bytes) : Array UInt32 := Id.run do
  let mut w := ((List.range 16).map fun i =>
    UInt32.ofNat (Wire.nat ((block.drop (4*i)).take 4))).toArray
  for i in [16:64] do
    let x := w[i-15]!
    let y := w[i-2]!
    let s0 := rr x 7 ^^^ rr x 18 ^^^ (x >>> 3)
    let s1 := rr y 17 ^^^ rr y 19 ^^^ (y >>> 10)
    w := w.push (w[i-16]! + s0 + w[i-7]! + s1)
  let mut v := h
  for i in [:64] do
    let a := v[0]!
    let b := v[1]!
    let c := v[2]!
    let e := v[4]!
    let f := v[5]!
    let g := v[6]!
    let ch := (e &&& f) ^^^ ((~~~e) &&& g)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t1 := v[7]! + (rr e 6 ^^^ rr e 11 ^^^ rr e 25) + ch + k[i]! + w[i]!
    let t2 := (rr a 2 ^^^ rr a 13 ^^^ rr a 22) + maj
    v := #[t1+t2,a,b,c,v[3]!+t1,e,f,g]
  return Array.zipWith (· + ·) h v

def sha256 (xs : Bytes) : Bytes := Id.run do
  let mut h : Array UInt32 := #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,
    0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  let mut rest := xs ++ [128] ++ List.replicate ((119 - xs.length % 64) % 64) 0 ++
    Wire.be 8 (8*xs.length)
  for _ in [:rest.length / 64] do
    h := compress h (rest.take 64)
    rest := rest.drop 64
  return h.toList.flatMap (fun x => Wire.word x.toNat)

private def constants : List UInt64 := [
  1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,
  0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,
  0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,
  0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,
  0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008]

private def rot : Array UInt64 :=
  #[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14]
private def rl (x n : UInt64) := (x <<< n) ||| (x >>> (64-n))

private def keccakRound (a : Array UInt64) (rc : UInt64) : Array UInt64 := Id.run do
  let c := (Array.range 5).map fun x => a[x]! ^^^ a[x+5]! ^^^ a[x+10]! ^^^ a[x+15]! ^^^ a[x+20]!
  let mut b := a
  for i in [:25] do
    let x := i % 5
    let y := i / 5
    let d := c[(x+4)%5]! ^^^ rl c[(x+1)%5]! 1
    b := b.set! (y + 5*((2*x+3*y)%5)) (rl (a[i]! ^^^ d) rot[i]!)
  let v := (Array.range 25).map fun i =>
    let row := i / 5 * 5
    b[i]! ^^^ ((~~~b[row+(i+1)%5]!) &&& b[row+(i+2)%5]!)
  return v.set! 0 (v[0]! ^^^ rc)

-- Keccak domain byte 0x01, not SHA3's 0x06.
def keccak256 (xs : Bytes) : Bytes := Id.run do
  let pad := 136 - xs.length % 136
  let mut rest := xs ++ (if pad == 1 then [129] else [1] ++ List.replicate (pad-2) 0 ++ [128])
  let mut a : Array UInt64 := Array.replicate 25 0
  for _ in [:rest.length / 136] do
    for i in [:17] do
      let w := UInt64.ofNat (Wire.nat (rest.take 8).reverse)
      a := a.set! i (a[i]! ^^^ w)
      rest := rest.drop 8
    a := constants.foldl keccakRound a
  return (a.toList.take 4).flatMap fun x => (Wire.be 8 x.toNat).reverse
end Hash

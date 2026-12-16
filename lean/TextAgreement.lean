import CheckedText
import MemoryEntry
import examples.hello_world.hello_world

namespace TextAgreement
open Soro Soro_Hello
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def reviewed : CheckedText.Entry :=
  ⟨"hello",true,"to",.text,.strings [.literal "Hello",.arg "to"]⟩
def name := "hello".toUTF8.toList
def metadata := WasmExpr.entryMetadata name [("to".toUTF8.toList,[0,0,0,16])] [0,0,3,234,0,0,0,16]
def literal : Bytes := [72,101,108,108,111]
def image := WasmMemory.stringPair literal

def enter (n : String) (args : List Val) : SoroM Unit := modify fun s => {s with
  entry := n, scope := args, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def host : CheckedText.Host SoroM where
  enter := enter
  log msg x := recordObs (.host "log" [.bytes "String" msg,.text "Symbol" x])
  invalid := throw .decode

def source (p : CheckedText.Entry) (x : Bytes) : SoroM (List Bytes) := do
  let .strings xs ← CheckedText.invoke host p "hello" (.text x) | throw .decode
  pure xs

theorem agrees (hp : p = reviewed) (x : Bytes) : source p x = entry_hello x := by
  subst p
  rfl

theorem execution (w : Nat) (x : Bytes) (tag : WasmMemory.accepts false w) :
    MemoryEntry.start image false w (.text x) =
      some (.strings [literal,x],[]) := by
  rw [MemoryEntry.guard_ok _ _ _ _ (by decide +kernel) (by decide +kernel) tag]
  rfl

def target (m : WasmMemory.Image) (w : Nat) (x : Bytes) : SoroM (List Bytes) := do
  enter "hello" [.bytes "String" x]
  let some (.strings xs,[]) := MemoryEntry.start m false w (.text x) | throw .decode
  pure xs

theorem transfer (hp : p = reviewed) (x : Bytes) (tag : WasmMemory.accepts false w) :
    target image w x = source p x := by
  rw [agrees hp,target,execution w x tag]
  rw [show literal = "Hello".toUTF8.toList by decide +kernel]
  rfl
end TextAgreement

import CheckedText
import MemoryEntry
import examples.logging.logging

namespace LogAgreement
open Soro Soro_Logging
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def reviewed : CheckedText.Entry :=
  ⟨"hello",false,"value",.symbol,.log (.literal "Hello {}") (.arg "value")⟩
def name := "hello".toUTF8.toList
def metadata := WasmExpr.entryMetadata name [("value".toUTF8.toList,[0,0,0,17])] []
def literal : Bytes := [72,101,108,108,111,32,123,125]
def image := WasmMemory.diagnostic literal

def enter (n : String) (args : List Val) : SoroM Unit := modify fun s => {s with
  entry := n, scope := args, pending := [], active := if s.ancestors.isEmpty then [] else s.active}
def host : CheckedText.Host SoroM where
  enter := enter
  log msg x := recordObs (.host "log" [.bytes "String" msg,.text "Symbol" x])
  invalid := throw .decode

def source (p : CheckedText.Entry) (x : String) : SoroM Unit := do
  let .unit ← CheckedText.invoke host p "hello" (.symbol x) | throw .decode
  pure ()

theorem agrees (hp : p = reviewed) (x : String) : source p x = entry_hello x := by
  subst p
  rfl

theorem execution (w : Nat) (x : String) (tag : WasmMemory.accepts true w) :
    MemoryEntry.start image true w (.symbol x) =
      some (.word 2,[(literal,x)]) := by
  rw [MemoryEntry.guard_ok _ _ _ _ (by decide +kernel) (by decide +kernel) tag]
  rfl

def target (m : WasmMemory.Image) (w : Nat) (x : String) : SoroM Unit := do
  enter "hello" [.text "Symbol" x]
  let some (.word 2,[(msg,v)]) := MemoryEntry.start m true w (.symbol x) | throw .decode
  recordObs (.host "log" [.bytes "String" msg,.text "Symbol" v])
  pure ()

theorem transfer (hp : p = reviewed) (x : String) (tag : WasmMemory.accepts true w) :
    target image w x = source p x := by
  rw [agrees hp,target,execution w x tag]
  rw [show literal = "Hello {}".toUTF8.toList by decide +kernel]
  rfl
end LogAgreement

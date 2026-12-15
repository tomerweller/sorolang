import MemberFrames
namespace CheckedAdmin
open WasmDecode WasmExecution WasmStorage
open CheckedView (vector push call const_run)
open MemberFrames (errorWord)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure Helper where
  view : Bool
  field : String
  storage : Nat
  key : String
  localName : String
  error : String
  code : Nat
  mode : String
  principal : String
  returned : String
  deriving DecidableEq

structure Prefix where
  name : String
  view : Bool
  params : List (String × String)
  dest : String
  target : String
  helper : Helper
  deriving DecidableEq

def reviewed : Helper :=
  ⟨false,"$roles_chief",2,"#Admin","admin","AdminNotSet",2001,"","admin","admin"⟩

structure Source (m : Type → Type) extends CheckedView.Source m String where
  missing : Nat → m String
  authorize : String → m Unit
  malformed : m String

variable {m : Type → Type} [Monad m] [LawfulMonad m]
def eval (s : Source m) (e : Helper) : m String := do
  if e.mode != "" || e.principal != e.localName || e.returned != e.localName then
    return ← s.malformed
  let some a ← s.read e.storage e.key | return ← s.missing e.code
  s.authorize a
  return a

def auth : Import := ([97],[48],1)
def key := WasmExpr.shortSymbol "Admin"
structure Links extends CheckedView.Links where
  abort : Nat
  authorize : Nat

structure Linked (is : List Import) (p : Links) : Prop where
  base : CheckedView.Linked is p.toLinks
  abort : is[p.abort]? = some MemberFrames.fail
  authorize : is[p.authorize]? = some auth

def guardAddr : Ops := [(34,1),(66,255),(131,0),(66,77),(82,0),(4,64),(0,0),(11,0),(32,1)]
def grant (p : Links) : Ops := [(34,2),(16,p.authorize),(26,0),(32,2)]
def required (p : Links) := [(167,0),(4,126),(32,0),(66,2),(16,p.get)] ++ guardAddr ++
  ([(5,0),(66,errorWord 2001),(16,p.abort),(0,0),(11,0)] ++ grant p)
def ops (p : Links) :=
  [(16,p.newVec),(66,key),(16,p.append),(34,0),(66,2),(16,p.has)] ++ required p

def requests : Trace := .request vector [] fun v => .request push [v,key] fun k =>
  .request hasKey [k,2] fun b => if b%2^32 = 0 then
    .request MemberFrames.fail [errorWord 2001] fun _ => .trap
  else .request fetch [k,2] fun a => if a &&& 255 = 77 then
    .request auth [a] fun _ => .result a
  else .trap

theorem branch (is : List Import) (p : Links) (f b : Nat) (l : Locals) :
    run is (f+4) (required p) [b] l = if b%2^32 = 0 then
      run is (f+1) ((16,p.abort)::(0,0)::grant p) [errorWord 2001] l else
      run is f ((16,p.get)::(guardAddr ++ grant p)) [2,l 0] l := rfl

theorem address (is : List Import) (f a : Nat) (tail : Ops) (l : Locals) :
    run is (f+7) (guardAddr ++ tail) [a] l =
      if a &&& 255 = 77 then run is f tail [a] (update l 1 a) else .trap := by
  refine Eq.trans (b := if (if a &&& 255 = 77 then 0 else 1 : Nat) = 0 then
    run is f tail [a] (update l 1 a) else .trap) ?_ ?_
  · rfl
  by_cases tag : a &&& 255 = 77 <;> simp [tag]

theorem runs {is : List Import} {p : Links} (h : Linked is p) (l : Locals) :
    run is 23 (ops p) [] l = requests := by
  simp only [ops,List.cons_append,List.nil_append,requests]
  rw [call h.base.1 22 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext v
  rw [const_run is 21,call h.base.2.1 20 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext k
  rw [CheckedView.tee_run is 19,const_run is 18,call h.base.2.2.1 17 _ _ _ rfl]
  apply congrArg (Trace.request _ _)
  funext b
  rw [branch is p 13,call h.abort 13 _ _ _ rfl,call h.base.2.2.2 12 _ _ _ rfl]
  split
  · rfl
  apply congrArg (Trace.request _ _)
  funext a
  rw [address is 5]
  split
  · exact call h.authorize 3 [(26,0),(32,2)] [a] (update (update (update l 0 k) 1 a) 2 a) rfl
  · rfl

theorem done : RankFrames.Ends requests := by
  unfold requests
  iterate 3 (apply Terminates.request; intro w _)
  split
  · exact .request fun _ _ => .trap
  apply Terminates.request
  intro a _
  split
  · exact .request fun _ _ => .result
  · exact .trap

abbrev Host (m : Type → Type) := Runtime m (Option String)
structure Laws (s : Source m) (h : Host m) (addr : String → Nat)
    extends CheckedView.Laws s.toSource h addr 2 "Admin" where
  abort : h.call MemberFrames.fail [errorWord 2001] none =
    (do let _ ← s.missing 2001; pure (2,none))
  authorize : ∀ a, h.call auth [addr a] none = (do s.authorize a; pure (2,none))

theorem agreement (s : Source m) (h : Host m) (addr : String → Nat) (c : Laws s h addr)
    (stop : ∀ k l : String → m Nat, (s.missing 2001 >>= k) = (s.missing 2001 >>= l)) :
    play h requests none = (do return addr (← eval s reviewed)) := by
  simp only [requests,play,key,c.newVec,c.append,c.has,bind_assoc,pure_bind]
  simp [eval,reviewed]
  apply congrArg (Bind.bind _)
  funext v
  cases v with
  | none =>
    simp [play,c.abort]
    rw [← bind_pure_comp]
    exact stop _ _
  | some a => simp [play,c.get,c.tag,c.authorize]
end CheckedAdmin

import examples.deep_contract_auth.a
import examples.deep_contract_auth.b
import examples.deep_contract_auth.c
import examples.tallies.tallies

open Soro

def linked : Network :=
  let net := Network.register {} "a" Soro_ContractA.contractModel
  let net := net.register "b" Soro_ContractB.contractModel
  let net := net.register "c" Soro_ContractC.contractModel
  net.register "t" Soro_Tallies.contractModel

def address := Val.text "Address"

-- A authorizes a specific descendant. Starting at B lacks that right.
#guard match linked.invoke {} "a" "call_b" [address "b",address "c"] with
  | .ok .unit w => w.active.isEmpty && (w.history.filter (fun o => o matches .auth ..)).length == 2
  | _ => false
#guard match linked.invoke {} "b" "authorized_fn_b" [address "a",address "c"] with
  | .invocation => true
  | _ => false

def incrementArgs := [address "alice", Val.number "u32" 3]
def grant (nonce : Int) : Credential :=
  ⟨"alice",nonce,10,⟨"t","increment",incrementArgs⟩,[]⟩

-- A second transaction sees both the committed storage and the consumed nonce.
#guard Id.run do
  let s : Frame := {sequence := 10, credentials := [grant 1]}
  let .ok (.number "u32" 3) w := linked.invoke s "t" "increment" incrementArgs | return false
  let .invocation := linked.invoke {s with toWorld := w} "t" "increment" incrementArgs | return false
  let next := {s with toWorld := w, credentials := [grant 2]}
  let .ok (.number "u32" 6) _ := linked.invoke next "t" "increment" incrementArgs | return false
  return true

-- A failing enclosing call discards an otherwise successful linked child.
def outer : Contract := fun route frame =>
  match route frame "t" "increment" incrementArgs with
  | .ok (.number "u32" 3) _ => .rejection 17
  | _ => .unmodeled

#guard Id.run do
  let s : Frame := {credentials := [grant 1]}
  let net := linked.register "outer" outer
  let .rejection 17 := net.invoke s "outer" "run" [] | return false
  let .ok (.number "u32" 3) _ := net.invoke s "t" "increment" incrementArgs | return false
  return true

-- A spender can only draw on a live approval. A read after expiry sees zero.
#guard Id.run do
  let s : Frame := {
    assets := fun k => if k == "asset" then some {} else none
    funds := fun _ owner => if owner == "alice" then 12 else 0
    allowed := ["alice"], sequence := 9 }
  let .ok .unit w := linked.invoke s "asset" "approve"
    [address "alice",address "bob",.number "i128" 8,.number "u32" 10] | return false
  let args := [address "bob",address "alice",address "carol",Val.number "i128" 5]
  let spend := {s with toWorld := w, allowed := ["bob"], sequence := 10}
  let .ok .unit post := linked.invoke spend "asset" "transfer_from" args | return false
  let .rejection _ := linked.invoke {spend with toWorld := post} "asset" "transfer_from" args
    | return false
  let .ok (.number "i128" 0) _ := linked.invoke {spend with toWorld := post, sequence := 11}
    "asset" "allowance" [address "alice",address "bob"] | return false
  return post.funds "asset" "alice" == 7 && post.funds "asset" "carol" == 5

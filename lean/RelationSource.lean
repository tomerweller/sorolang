import RelationValues
namespace RelationSource
open CheckedRemoval (Function)
abbrev Union := List (String × List String)
structure Entry where
  caller : Function
  index : Nat
  helper : Function
  outer : Union
  individual : Union
  organization : Union
  deriving DecidableEq
def people := ["Residence","Citizenship","SourceOfFunds","TaxResidency"]
def companies := ["Incorporation","OperatingJurisdiction","TaxJurisdiction","SourceOfFunds"]
def variants (names : List String) : Union :=
  names.map (fun s => (s,["u32"])) ++ [("Custom",["Symbol","u32"])]
def branches (tag arg : String) (names : List String) : CheckedTransfer.Body :=
  let x := ("value",arg,tag ++ "CountryRelation",0)
  let country := ("value","c","u32",0)
  [("branch",tag,"u32",2),("match","match:","u32",6),x] ++
    names.flatMap (fun s => [("branch",s,"u32",2),country,country]) ++
    [("branch","Custom","u32",3),country,("value","label","Symbol",0),country,x]
def reviewed (restricted : Bool) (index : Nat) : Entry :=
  ⟨("on_created",[("to","AccountSnapshot"),("_amount","i128"),("token","Address")],
    [("stmt","do","",1),("call","@$countries_receive","void",3),("value","token","Address",0),
     ("field",".address","Address",1),("value","to","AccountSnapshot",0),
     ("value",if restricted then "true" else "false","bool",0)]),index,
    ("$countries_code",[("relation","CountryRelation")],
      [("stmt","return","",1),("match","match:","u32",3),("value","relation","CountryRelation",0)] ++
        branches "Individual" "person" people ++ branches "Organization" "org" companies),
    [("Individual",["IndividualCountryRelation"]),("Organization",["OrganizationCountryRelation"])],
    variants people,variants companies⟩
end RelationSource

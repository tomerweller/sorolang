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
  stepIndex : Nat
  step : Function
  accumulator : CheckedTransfer.Fields
  data : CheckedTransfer.Fields
  queries : Nat × Nat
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
def callback (restricted : Bool) : Function :=
  let state := ("value","state","Lookup",0)
  let token := ("field",".token","Address",1)
  let mode := ("field",".restrict","bool",1)
  let country := ("value","country","u32",0)
  let call := fun (r : Bool) => ("call",(if r == restricted then "@" else "@$countries_") ++
    (if r then "is_country_restricted" else "is_country_allowed"),"bool",2)
  ("$countries_lookup",[("state","Lookup"),("entry","CountryData"),("i","u32")],
    [("stmt","let","country",1),("call","@$countries_code","u32",1),
     ("field",".country","CountryRelation",1),("value","entry","CountryData",0),
     ("stmt","let","found",1),("logic","||","bool",2),("field",".found","bool",1),state,
     ("branch","if:","bool",3),mode,state,call true,token,state,country,call false,token,state,country,
     ("stmt","return","",1),("construct","@Lookup","Lookup",3),token,state,mode,state,
     ("value","found","bool",0)])
def reviewed (restricted : Bool) (index step : Nat) (queries : Nat × Nat) : Entry :=
  ⟨("on_created",[("to","AccountSnapshot"),("_amount","i128"),("token","Address")],
    [("stmt","do","",1),("call","@$countries_receive","void",3),("value","token","Address",0),
     ("field",".address","Address",1),("value","to","AccountSnapshot",0),
     ("value",if restricted then "true" else "false","bool",0)]),index,
    ("$countries_code",[("relation","CountryRelation")],
      [("stmt","return","",1),("match","match:","u32",3),("value","relation","CountryRelation",0)] ++
        branches "Individual" "person" people ++ branches "Organization" "org" companies),
    [("Individual",["IndividualCountryRelation"]),("Organization",["OrganizationCountryRelation"])],
    variants people,variants companies,step,callback restricted,
    [("token","Address"),("restrict","bool"),("found","bool")],
    [("country","CountryRelation"),("metadata","Val")],queries⟩
end RelationSource

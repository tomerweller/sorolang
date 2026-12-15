import RelationSource
namespace RegistrySource
structure Entry where
  nested : RelationSource.Entry
  index : Nat
  receive : CheckedRemoval.Function
  storage : Nat
  key : String
  missing : Nat
  absent : Nat
  blocked : Nat
  deriving DecidableEq
def reviewed (e : RelationSource.Entry) (index : Nat) : Entry :=
  let token := ("value","token","Address",0)
  let mode := ("value","restrict","bool",0)
  let found := ("field",".found","bool",1)
  let result := ("value","result","Lookup",0)
  let neg := ("logic","!","bool",1)
  let either := ("logic","||","bool",2)
  ⟨e,index,("$countries_receive",[("token","Address"),("recipient","Address"),("restrict","bool")],
    [("stmt","let","irs",1),("require","IdentityRegistryNotSet","Address",1),
     ("read","#$countries_registries","Option<Address>",1),token,
     ("stmt","extend","$countries_registries",3),token,("value","501120","u32",0),
     ("value","518400","u32",0),("stmt","let","entries",1),
     ("external","CountryRegistry.get_country_data_entries","Vec<CountryData>",2),
     ("value","irs","Address",0),("value","recipient","Address",0),("stmt","let","result",1),
     ("builtin","@fold","Lookup",3),("value","entries","Vec<CountryData>",0),
     ("construct","@Lookup","Lookup",3),token,mode,("value","false","bool",0),
     ("call","$countries_lookup","Lookup",0),
     ("stmt","check","CountryNotAllowed",1),either,mode,found,result,
     ("stmt","check","CountryRestricted",1),either,neg,mode,neg,found,result]),1,"Registry",396,386,387⟩
end RegistrySource

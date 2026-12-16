import ScoreWrite
namespace ScoreRead
abbrev Entry := CheckedRemoval.Function × CheckedRemoval.Function
def reviewed : Entry :=
  let user := ("value","user","Address",0)
  let score := ("value","score","Score",0)
  let one := ("value","1","u32",0)
  let zero := ("value","0","u32",0)
  let points := ("value","points","u32",0)
  let ret := ("stmt","return","",1)
  (("get_score",[("user","Address")],
    [("stmt","let","score",1),("require","trap","Score",1),
     ("read","#scores","Option<Score>",1),user,ret,("branch","if:","Score",3),
     ("compare","==","bool",2),("default","@read_or","u32",2),
     ("read","#versions","Option<u32>",1),user,one,one,("call","@migrate","Score",2),
     user,("field",".points","u32",1),score,score]),
   ("migrate",[("user","Address"),("points","u32")],
    [("stmt","do","",1),("call","@set_score","void",3),user,points,zero,ret,
     ("construct","@Score","Score",2),points,zero]))
end ScoreRead

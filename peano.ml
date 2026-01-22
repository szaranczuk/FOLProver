open Nat 
open Logic

module PeanoScheme : LanguageScheme = struct
  let funsym = [("+", 2); ("⋅", 2); ("0", 0); ("1", 0)]
  let relsym = [("≤", 2); ("=", 2)]
end

module PeanoL = MakeLanguage(PeanoScheme)
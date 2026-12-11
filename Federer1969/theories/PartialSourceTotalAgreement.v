(** Federer (1969), 2.3.8, pp. 78–79:
    restriction keeps only the original function
    values on its exact source set. This
    set-theoretic equality is used for the
    local-map reduction in 4.1.30, p. 388. *)
From mathcomp Require Import all_boot classical_sets.
From Federer Require Import PartialFunctionUP PartialFunctionBasic
  PartialFunctionSourceRestriction PartialFunctionExtensionality.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** Source for [partial_source_total_agreement]: two total
    maps agreeing on A have identical partial
    source restrictions to A, supporting 2.3.8,
    pp. 78–79. Equality outside A is not required. *)
Theorem partial_source_total_agreement (X Y:Type) (A:X->Prop) (f g:X->Y):
  (forall x,A x->f x=g x)->
  partial_function_source_restrict A (partial_function_total f)=
    partial_function_source_restrict A (partial_function_total g).
Proof.
move=>hAgreement;apply:partial_function_graph_extensionality=>x y.
change (A x /\ f x=y <-> A x /\ g x=y).
split.
- move=>[hX hValue];split;first exact:hX.
  exact:eq_trans (esym (@hAgreement x hX)) hValue.
- move=>[hX hValue];split;first exact:hX.
  exact:eq_trans (@hAgreement x hX) hValue.
Qed.

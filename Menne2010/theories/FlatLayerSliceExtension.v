(** Menne (2010), proof of 3.1, p. 379.
    Agreement on compact subsets of a coordinate box gives
    equality of the restricted measures there. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section SliceExtension.
Variables (R : realType) (X : topologicalType).
Variables (mu nu : set X -> \bar R) (G : set X).
Hypotheses (measure_mu : is_measure mu) (radon_mu : is_radon_measure mu).
Hypotheses (measure_nu : is_measure nu) (radon_nu : is_radon_measure nu).

Theorem menne_flat_layer_slice_extend :
  open G ->
  (forall C, compact C -> C `<=` G -> mu C = nu C) ->
  forall A, A `<=` G -> mu A = nu A.
Proof.
move=> open_G compact_agreement.
have open_agreement U : open U -> U `<=` G -> mu U = nu U.
  move=> open_U U_G; apply/le_anti/andP; split.
  - apply: (radon_inner_least radon_mu open_U)=> C compact_C C_U.
    rewrite (compact_agreement C compact_C (subset_trans C_U U_G)).
    exact: (@measure_mono R X nu measure_nu C U C_U).
  - apply: (radon_inner_least radon_nu open_U)=> C compact_C C_U.
    rewrite -(compact_agreement C compact_C (subset_trans C_U U_G)).
    exact: (@measure_mono R X mu measure_mu C U C_U).
move=> A A_G; apply/le_anti/andP; split.
- apply: (radon_outer_greatest radon_nu)=> U open_U A_U.
  have inside : A `<=` U `&` G by move=> x hx; split; [exact: A_U | exact: A_G].
  have h := @measure_mono R X mu measure_mu A _ inside.
  rewrite (open_agreement (U `&` G) (openI open_U open_G) (fun x hx => hx.2)) in h.
  exact: le_trans h (@measure_mono R X nu measure_nu (U `&` G) U (fun x hx => hx.1)).
- apply: (radon_outer_greatest radon_mu)=> U open_U A_U.
  have inside : A `<=` U `&` G by move=> x hx; split; [exact: A_U | exact: A_G].
  have h := @measure_mono R X nu measure_nu A _ inside.
  rewrite -(open_agreement (U `&` G) (openI open_U open_G) (fun x hx => hx.2)) in h.
  exact: le_trans h (@measure_mono R X mu measure_mu (U `&` G) U (fun x hx => hx.1)).
Qed.

End SliceExtension.

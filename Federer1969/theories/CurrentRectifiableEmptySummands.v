(** Federer (1969), 4.1.30, pp. 387–388:
    when the nonzero locus is empty, both
    intrinsic coefficients have the total zero graph.
    This follows from their original outside-W clause,
    without an approximate differential outside its domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals.
From Federer Require Import GrassmannAbbreviations ExteriorGrading
  PartialFunctionUP CurrentRectifiableNormalisedImageUP
  CurrentRectifiableNormalisedImageSealed CurrentRectifiableDifferentialImageUP
  CurrentRectifiableDifferentialImageSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_empty_normalised_image]: the
    zero summand outside W in 4.1.30,
    p. 388, applies everywhere when W is empty. *)
Lemma current_rectifiable_empty_normalised_image (R:realType) n nu m
    (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) x:
  partial_function_graph
    (@CurrentRectifiableNormalisedImage.value R n nu m set0 G xi) x 0.
Proof.
apply:(@CurrentRectifiableNormalisedImage.laws R n nu m set0 G xi x 0%R).2.
left;by split.
Qed.

(** Source for [current_rectifiable_empty_differential_image]: the
    unnormalised action coefficient outside W in 4.1.30,
    pp. 387–388, also retains its total zero graph. *)
Lemma current_rectifiable_empty_differential_image (R:realType) n nu m
    (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m) x:
  partial_function_graph
    (@CurrentRectifiableDifferentialImage.value R n nu m set0 G xi) x 0.
Proof.
apply:(@CurrentRectifiableDifferentialImage.laws R n nu m set0 G xi x 0%R).2.
left;by split.
Qed.

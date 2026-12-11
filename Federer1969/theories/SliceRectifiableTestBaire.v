(** Federer (1969), 4.3.8 (1), p. 444, applied to test forms: every
    phi in D^n(R^n) is a bounded Baire form of degree n on R^n (4.3.1,
    p. 435), so that 4.3.7, p. 443, applies to it.
    Proof detail supplied: the values of a test form are continuous
    (4.1.1, p. 344), hence Baire (2.2.15, p. 70), and their comass is
    bounded by the zeroth seminorm on a compact set containing the
    support, and vanishes outside it. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  SmoothCompactSet SmoothTestSpaces SmoothTestEvaluation
  SmoothFunctionTopology CurrentCoefficientNorms CurrentDomain
  CurrentSpaces CurrentSupportGeometry CurrentTestSupportValueZero
  BaireFunctionUP BaireFunctions MapSliceTopAction MapSliceTestDense
  MapSliceFlatBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceRectifiableTestBaire.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation FullY:=(fun _:Y=>True).
Local Notation hFullY:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation DY:=(@current_test_space R h2 n FullY hFullY n).

(** Source for [slice_rectifiable_test_form_baire]: "phi in D^n(R^n)"
    used as a "bounded Baire form phi of degree n on R^n", Federer
    4.3.1, p. 435, in the proof of 4.3.8 (1), p. 444.  Supporting
    lemma. *)
Lemma slice_rectifiable_test_form_baire (phi:DY):
  is_map_slice_bounded_baire_form h2
    (@current_test_value R h2 n FullY hFullY n phi).
Proof.
split.
  apply:continuous_baire_function.
  exact:(@map_slice_test_value_continuous R h2 n FullY hFullY n phi).
have[C hC]:=smooth_test_support_bound
  (@current_smooth_space_laws R h2 n FullY hFullY n) phi.
pose b:=smooth_function_derivative_seminorm
  (@current_smooth_derivative_laws R h2 n FullY hFullY n) C 0%N
  (smooth_test_inclusion (@current_smooth_space_laws R h2 n FullY hFullY n)
    phi).
exists (Num.max 0 b);split;first by rewrite le_max lexx.
move=>y;have[hy|hy]:=pselect (smooth_compact_carrier C y).
  apply:(le_trans _ (_:b<=Num.max 0 b));last by rewrite le_max lexx orbT.
  have:=@map_slice_test_value_bound R h2 n n FullY hFullY C phi
    (exist _ y (mem_set (I:FullY y))) hy.
  by [].
rewrite (current_test_value_outside_support_bound hC hy).
rewrite (real_seminorm_zero (@current_form_comass_real_norm R h2 n n).1).
by rewrite le_max lexx.
Qed.
End SliceRectifiableTestBaire.

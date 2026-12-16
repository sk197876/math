(** OpenAI (2026), Lemma 7.2. A smooth test with a uniform price. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormAffineDomainDifferentials.
From OpenAI2026aer Require Import GluedJet BaseDilation FitTestRescale FitPatchData.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities NormUnitBumpUP NormUnitBumpSealed
  InnerSmoothUnitBump HilbertFormCompactness FiniteCoordinates NormOpenDomainLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FailureSplitBump.
Variables (R : realType) (m : nat).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation NX := (inner_norm IP).
Local Notation gx := (inner_norm_real_norm IP).
Local Notation Y := (R^o).
Local Notation NY := (fun z : Y => `|z|).
Local Notation gy := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).
Local Notation theta := (inner_smooth_unit_bump IP).
Local Notation test := (@aer_fit_test R m).

(** Source for [aer_failure_split_dilate]: blueprint eq:ce:moment.
    A derivative of order i acquires the factor D to the
    power i, independently of the centre of the test. *)
Lemma aer_failure_split_dilate (D : R) k : 0 < D ->
    exists B, 0 < B /\ forall z : X, jet setT (fun x => theta (D *: x+z)) k 1 B.
Proof.
move=> dp.
have smooth : norm_class gx gy setT theta k :=
  @NormUnitBump.smooth R X NX _ gx (inner_product_squared_norm_specification IP)
    Z ev ZN law k.
have one i : exists M, 0 < M /\ forall z x v,
    HD setT (fun x => theta (D *: x+z)) i x v -> ZN i v <= M.
  have [F [A [df [ap [bound _]]]]] :=
    @inner_smooth_unit_bump_derivative_bounds R X _ IP m
      (@coordinate_basis R m) (@coordinate_basisP R m) Z ev ZN law i.
  have ip := exprn_gt0 i dp.
  exists (D^+i*A); split; first exact (mulr_gt0 ip ap).
  move=> z x v dv.
  have dd := @norm_higher_differential_affine_precomposition R X Y NX NY gx gy
    Z ev ZN law setT (fun x _ => norm_full_domain_interior NX x) theta D z i F
    (fun x _ => df x) x I.
  rewrite (norm_higher_differential_unique gx gy law dv dd)
    (real_seminorm_scale (gb i).1) (gtr0_norm ip).
  exact (ler_wpM2l (ltW ip) (bound _)).
have all j : exists B, 0 < B /\ forall i, (i <= j)%N -> forall z x v,
    HD setT (fun x => theta (D *: x+z)) i x v -> ZN i v <= B.
  elim: j=> [|j ih].
  - have [B [bp bound]] := one 0%N.
    exists B; split=> // i; by rewrite leqn0=> /eqP ->.
  have [A [ap low]] := ih.
  have [B [bp high]] := one j.+1.
  exists (A+B); split; first exact (addr_gt0 ap bp).
  move=> i; rewrite leq_eqVlt=> /orP[/eqP ->|ij] z x v h.
  - by apply: le_trans (high _ _ _ h) _; rewrite lerDr ltW.
  by apply: le_trans (low _ ij _ _ _ h) _; rewrite lerDl ltW.
have [B [bp bound]] := all k.
exists B; split=> // z; split.
- exact (@aer_base_preimage_class R X Y NX NY gx gy z D setT theta k smooth).
move=> i ik x _ v dv; rewrite expr1n divr1.
exact (bound i ik z x v dv).
Qed.

(** Source for [aer_failure_split_test]: blueprint eq:ce:moment
    and ce:failed. The price B depends on the radius r in
    units of the fitting radius, and on the order k of
    the jet. It is the same at every centre. *)
Theorem aer_failure_split_test k (r : R) : 0 < r <= 1 ->
    exists B, 0 < B /\ forall z : X, NX z <= 68 ->
      exists u : X -> R, [ /\ test k (fun x => B^-1*u x),
        (forall x, 0 <= u x <= 1),
        (forall x, NX (x-z) <= r -> u x = 1) &
        forall x, 2*r <= NX (x-z) -> u x = 0 ].
Proof.
move=> /andP[rp hi].
have dp : 0 < r^-1 by rewrite invr_gt0.
have [B [bp reg]] := aer_failure_split_dilate k dp.
have bump := inner_smooth_unit_bump_laws IP.
exists B; split=> // z small.
pose u x := theta (r^-1 *: (x-z)).
have outer x (far : 2*r <= NX (x-z)) : u x = 0.
  apply: (norm_unit_bump_outer bump).
  by rewrite (real_seminorm_scale gx.1) (gtr0_norm dp) mulrC ler_pdivlMr.
exists u; split=> //.
- split.
  + have diff : jet setT u k 1 B.
      have same : u = (fun x => theta (r^-1 *: x + -(r^-1 *: z))).
        by apply: funext=> x; rewrite /u scalerBr.
      by rewrite same.
    have post := @aer_fit_jet_scalar R X Y NX NY gx gy setT u k 1 B B^-1 diff.
    by rewrite (gtr0_norm (ltac:(by rewrite invr_gt0) : 0 < B^-1))
      mulVf ?lt0r_neq0 // in post.
  move=> x far; rewrite outer ?mulr0 //.
  have tri := inner_norm_triangle IP (x-z) z.
  by rewrite subrK in tri; lra.
- by move=> x; exact (norm_unit_bump_range bump _).
move=> x close; apply: (norm_unit_bump_inner bump).
by rewrite (real_seminorm_scale gx.1) (gtr0_norm dp) mulrC ler_pdivrMr // mul1r.
Qed.
End FailureSplitBump.

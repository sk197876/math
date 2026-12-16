(** Calderón–Zygmund (1952), Chapter I. A smooth kernel
    homogeneous of degree minus the dimension outside the unit ball. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import TensorUP Hom RealNormUP HilbertFormCompactness
  NormDifferentialUP NormDifferentialConvexBound NormConvexHullDiameter.
From Federer Require Import NormDifferentialLinear NormDifferentialArithmetic
  NormDifferentialSubtraction ProductInnerDifferential.
From Federer Require Import CompactFiniteCover EuclideanClosedBallCompact
  NormClassOneUP NormRegularity NormDifferentialLocalAgreement.
From CalderonZygmund1952 Require Import KernelOscillation KernelDilation CompactDerivative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ExteriorKernel.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Variable k : V -> R.
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).

(** Source for [cz_exterior_kernel]: blueprint lem:cancel,
    before eq:cancel:segment. The regularisation leaves the
    homogeneous formula unchanged outside the unit ball. *)
Definition cz_exterior_kernel :=
  forall (p : V) (s : R), 0 < s -> 1 < N p -> 1 < N (s *: p) ->
    k p = s^+m * k (s *: p).

(** Source for [cz_exterior_rescale]: blueprint lem:cancel,
    eq:cancel:segment. Move an exterior point to the sphere of
    radius two and keep the identity on a neighbourhood. *)
Lemma cz_exterior_rescale (p : V) :
  cz_exterior_kernel -> 2 < N p ->
  let s := 2/N p in
  [ /\ 0 < s <= 1, N (s *: p) = 2 &
    forall u, N u < N p/2 -> k (p+u) = s^+m * k (s *: (p+u)) ].
Proof.
move=> hom far s.
have np := lt_trans (ltr0n R 2) far.
have sp : 0 < s by rewrite /s divr_gt0.
have s1 : s <= 1 by rewrite /s ler_pdivrMr // mul1r ltW.
split; first by rewrite sp s1.
- by rewrite inner_normZ (ger0_norm (ltW sp)) /s divfK ?(gt_eqF np).
move=> u near.
have tri := inner_norm_triangle hB (p+u) (-u).
rewrite addrK inner_normN in tri.
have small : 2*N u < N p by rewrite mulrC -ltr_pdivlMr ?ltr0n.
have low : N p < 2*N (p+u) by move: tri small; lra.
apply: (hom _ _ sp).
- by move: far low; lra.
rewrite inner_normZ (ger0_norm (ltW sp)) /s mulrAC ltr_pdivlMr //.
by rewrite mul1r.
Qed.

(** Source for [cz_exterior_derivative]: blueprint lem:cancel,
    before eq:cancel:segment. The derivative estimate on the
    closed ball of radius two and the exterior formula give
    decay of order m+1 on the whole space. *)
Theorem cz_exterior_derivative :
  cz_exterior_kernel -> norm_class hN hR (fun _ => True) k 1%N ->
  exists C, 0 <= C /\ cz_kernel_derivative 1 C k.
Proof.
move=> hom smooth.
have [A [an bound]] := cz_compact_derivative 2 smooth.
exists (3^+m.+1*A); split; first by rewrite mulr_ge0 ?exprn_ge0 ?ler0n.
move=> p; have pn := inner_norm_nonnegative hB p.
have one := addr_ge0 ler01 pn.
case: (leP (N p) 2)=> [near|far].
- have [L [ld lb]] := bound p near.
  exists L; split=> // v.
  have le : 1+N p <= 3 by move: near; lra.
  rewrite mulrC -mulrA.
  exact (ler_pM (exprn_ge0 _ one) (normr_ge0 _) (lerXn2r _ one (ler0n _ _) le) (lb v)).
pose s := 2/N p.
have [/andP[sp s1] norm eq] := @cz_exterior_rescale p hom far.
have near : N (s *: p) <= 2 by rewrite norm.
have [L [ld lb]] := bound (s *: p) near.
exists ((s^+m*s) *: L); split.
- have np := lt_trans (ltr0n R 2) far.
  apply: (@norm_differential_local_agreement R V R^o N abs hN
    (fun _ => True) (fun _ => True) (fun x => s^+m*k (s *: x)) k p _ (N p/2)).
  + by rewrite divr_gt0.
  + by move=> u _.
  + by move=> u hu _; symmetry; exact: eq.
  exact (cz_scaled_differential (s^+m) ld).
move=> v; rewrite hom_scaleE.
change (`|s^+m*s*L v|*(1+N p)^+m.+1 <= 3^+m.+1*A*N v).
have sn := ltW sp.
have small : s*(1+N p) <= 3.
  have e : s*N p = 2.
    by move: norm; rewrite inner_normZ (ger0_norm sn).
  rewrite mulrDr mulr1 e /s; by move: s1; lra.
have sc := mulr_ge0 sn one.
rewrite normrM (ger0_norm (mulr_ge0 (exprn_ge0 _ sn) sn)) -exprSr mulrAC -exprMn -mulrA.
exact (ler_pM (exprn_ge0 _ sc) (normr_ge0 _) (lerXn2r _ sc (ler0n _ _) small) (lb v)).
Qed.
End ExteriorKernel.

(** Calderón–Zygmund (1952), Chapter I. Dilation of the
    derivative estimate at the regularisation scale. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric MetricClosedBalls CoveringFamilyUP.
From Federer Require Import MeasureUP MeasureBasic GeometricPowerBounds.

From Federer Require Import Hom RealNormUP HilbertFormCompactness
  NormDifferentialUP NormDifferentialConvexBound NormConvexHullDiameter.
From Federer Require Import NormDifferentialLinear NormDifferentialArithmetic
  NormDifferentialSubtraction ProductInnerDifferential.
From CalderonZygmund1952 Require Import KernelOscillation.

From Federer Require Import TensorUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section KernelDilation.
Variables (R : realType) (m : nat).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation B := (@metric_closed_ball R X).
Local Notation V := (R_n R m).
Local Notation hN := (inner_norm_real_norm hB).
Local Notation abs := (fun x : R^o => `|x|).
Variables (h C : R) (k : V -> R).
Local Notation hR := (@scalar_absolute_value_norm R).
Local Notation Id := (hom_of_linear (linear_id V)).
Local Notation diff := (@has_norm_differential R V R^o N abs (fun _ => True)).

(** Source for [cz_kernel_dilate]: blueprint eq:weak:epsilon
    and OpenAI Lemma 2.4. Dilation with the homogeneity of a
    second derivative of the Newtonian potential. *)
Definition cz_kernel_dilate (x : V) := (h^+m)^-1 * k (h^-1 *: x).

(** Source for [cz_scaled_differential]: blueprint lem:cancel,
    before eq:cancel:segment. Chain rule for a scalar kernel
    evaluated after a source dilation. *)
Lemma cz_scaled_differential (p : V) (s z : R) (L : Hom V R^o) :
  diff k (s *: p) L ->
  diff (fun x => z * k (s *: x)) p ((z*s) *: L).
Proof.
move=> ld.
have inside : norm_domain_interior N (fun _ => True) p by exists 1; split=> //; exact: ltr01.
have bound : norm_bounded_linear N N Id by exists 1; split; [exact: ler01|move=> v; rewrite mul1r].
have lin := @norm_differential_linear R V V N N hN hN (fun _ => True) p Id inside bound.
have dil := norm_differential_scale hN hN s lin.
have comp := @norm_differential_compose_on R V V R^o N N abs hN hN hR
  (fun _ => True) (fun _ => True) (fun x => s *: x) k p (s *: Id) L
  (fun _ _ => I) dil ld.
have eq : hom_comp L (s *: Id) = s *: L.
  by apply: hom_ext=> v; rewrite hom_compE !hom_scaleE linearZ.
rewrite -scalerA -eq; exact (norm_differential_scale hN hR z comp).
Qed.

(** Source for [cz_dilate_bound]: blueprint eq:cancel:difference.
    The extra inverse factor in the derivative cancels against
    the extra power of the regularised distance. *)
Lemma cz_dilate_bound :
  0 < h -> cz_kernel_derivative 1 C k ->
  cz_kernel_derivative h C cz_kernel_dilate.
Proof.
move=> hp dk p; have [L [ld lb]] := dk (h^-1 *: p).
exists (((h^+m)^-1*h^-1) *: L); split.
- exact (@cz_scaled_differential p h^-1 (h^+m)^-1 L ld).
move=> v; rewrite hom_scaleE.
change (`|(h^+m)^-1*h^-1*L v| * (h+N p)^+m.+1 <= C*N v).
have ip : 0 < h^-1 by rewrite invr_gt0.
have eq : 1 + N (h^-1 *: p) = h^-1*(h+N p).
  by rewrite inner_normZ (ger0_norm (ltW ip)) mulrDr mulVf ?(gt_eqF hp).
move: (lb v); rewrite eq exprMn=> cmp.
have nn : 0 <= (h^+m)^-1*h^-1 by rewrite mulr_ge0 ?invr_ge0 ?exprn_ge0 ?ltW.
rewrite normrM (ger0_norm nn).
rewrite [_ * `|L v|]mulrC -mulrA.
by move: cmp; rewrite [h^-1 ^+ m.+1]exprS exprVn [h^-1 * _]mulrC.
Qed.

(** Source for [cz_difference_bound]: blueprint lem:cancel,
    before eq:cancel:segment and OpenAI Lemma 2.4. Subtract the
    kernel at unit scale to obtain a kernel of bounded support. *)
Lemma cz_difference_bound :
  0 < h -> h <= 1 -> cz_kernel_derivative 1 C k ->
  cz_kernel_derivative h (C+C) (fun x => cz_kernel_dilate x-k x).
Proof.
move=> hp h1 dk p.
have [L [ld lb]] := cz_dilate_bound hp dk p.
have [M [md mb]] := dk p.
exists (L-M); split; first exact (norm_differential_subtract hN hR ld md).
move=> v.
have eq : (L-M) v = L v - M v by [].
have pn := inner_norm_nonnegative hB p.
have pos := addr_ge0 (ltW hp) pn.
have high := lerD h1 (lexx (N p)).
rewrite eq mulrDl.
apply: (le_trans (ler_wpM2r (exprn_ge0 m.+1 pos) (ler_normB (L v) (M v)))).
rewrite mulrDl; apply: lerD (lb v) _.
apply: (le_trans _ (mb v)).
exact (ler_wpM2l (normr_ge0 _) (lerXn2r _ pos (le_trans pos high) high)).
Qed.
End KernelDilation.

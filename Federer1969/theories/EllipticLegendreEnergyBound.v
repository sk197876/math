(** Federer (1969), 5.2.3, p. 534: the energy inequality
    in the Fourier argument for the converse of the Legendre
    necessity. If the kernel field G stays within c of
    iota D theta on the support of the gradient, then
    iota times the integral of d(D theta, D theta) is at
    least - Md c Lam, where Md bounds d and Lam is the
    integral of |D theta|. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear BilinearNegation GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness RealNormUP CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP
  SummableRealArithmetic EllipticGradientTestBound
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed
  EllipticSystemForms EllipticLegendreCosineSums
  EllipticLegendreFourierPairing EllipticLegendreKernelPairing.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EnergyBound.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation N := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation S := (@CircularTrigonometry.sine R).
Local Notation C := (@CircularTrigonometry.cosine R).
Local Notation r1 := (@euclidean_rank_one_hom R m k).
Variable theta : X -> Y.
Local Notation D := (@current_map_differential R m k setT theta).
Variables sg ta : X -> Y.
Hypothesis hMom : forall w : X,
  legendre_hom_integral (fun x => C (B x w) *: D x) (r1 w (sg w)) /\
  legendre_hom_integral (fun x => S (B x w) *: D x) (- r1 w (ta w)).
Local Notation G := (legendre_kernel_field sg ta).

(** Source for [legendre_energy_lower]: the lower bound
    for iota times the energy of d in the Fourier argument
    behind Federer 5.2.3, p. 534. *)
Lemma legendre_energy_lower (d : H -> H -> R^o)
    (hd : @TensorUP.bilinear R H H R^o d) (Md : R)
    (s : seq (R * X)) (E Lam iota c : R) :
  (forall u v, `|d u v| <= Md * N u * N v) ->
  (forall (v : X) (y : Y), 0 <= d (r1 v y) (r1 v y)) ->
  legendre_cosine_weights s ->
  is_measure_integral mu
    (real_total_integrand (fun x : T => d (D x) (D x))) E%:E ->
  is_measure_integral mu (real_total_integrand (fun x : T => N (D x))) Lam%:E ->
  0 <= Md -> 0 <= c ->
  (forall x, D x <> 0 -> N (G s x - iota *: D x) <= c) ->
  - (Md * c * Lam) <= iota * E.
Proof.
move=> hMd hr hs hE hLam hMd0 hc hApprox.
pose hm := euclidean_lebesgue_is_measure R m.
have hV := legendre_kernel_field_energy hMom hd s.
have hV0 := legendre_kernel_field_energy_nonneg sg ta hs hr.
set V := \sum_(q <- s) _ in hV hV0.
have hW := real_total_integral_subtract hm hV
  (real_total_integral_scale hm iota hE).
have hW' := real_total_integral_scale hm (Md * c) hLam.
have hLe := elliptic_total_integral_le hm hW hW'.
have hBound : V - iota * E <= Md * c * Lam.
  apply: hLe=> x.
  have -> : d (D x) (G s x) - iota * d (D x) (D x) =
      d (D x) (G s x - iota *: D x).
    by rewrite (bilDr hd) (bilNr hd) (bilZr hd).
  case: (pselect (D x = 0))=> [->|hx].
    by rewrite (bil0l hd) inner_norm0 mulr0.
  apply: le_trans (ler_norm _) _.
  apply: le_trans (hMd _ _) _.
  have hN0 := inner_norm_nonnegative hH (D x).
  have := ler_wpM2l (mulr_ge0 hMd0 hN0) (hApprox x hx).
  by move=> h; apply: le_trans h _; rewrite -mulrA [N (D x) * c]mulrC mulrA.
lra.
Qed.
End EnergyBound.

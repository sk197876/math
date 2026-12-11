(** Federer (1969), 5.2.3, pp. 536–537: the sharp difference
    of the two radii in the homogeneous case follows by
    taking the supremum of the allowed cutoff radii. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerMetric InnerNorm HilbertFormCompactness RealNormUP
  CurrentMapDifferential EuclideanLebesgueDimensions SymmetricForms SymmetricOperatorNorm
  MeasureSubsetIntegral SummableRealFunctionUP EllipticSystemForms ConstantEllipticHarmonic
  EllipticRadiusCutoff EllipticHomogeneousEstimate EllipticEnergyEstimates.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RadiusBound.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation N := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable U : set X.
Variable A : S_m H R^o 2.
Variables c M : R.
Variable f : X -> Y.
Variable b : X.
Variables r rho a p : R.
Local Notation Br := [set x : T | NX (x - b) < r].
Local Notation BR := [set x : T | NX (x - b) < rho].
Local Notation Df := (@current_map_differential R m k U f).
Local Notation Isub := (fun (B : set T) (g : T -> R) (q : R) =>
  is_measure_subset_integral mu B (real_total_integrand g) q%:E).

(** Source for [elliptic_homogeneous_gradient_estimate]: the
    homogeneous estimate of Federer 5.2.3, pp. 536–537,
    with local L² norms determined by their squared integrals. *)
Theorem elliptic_homogeneous_gradient_estimate :
  0 <= M -> (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R) A <= M%:E)%E ->
  is_strong_ellipticity_bound A c -> is_constant_elliptic_harmonic U A f ->
  0 < r -> r < rho -> BR `<=` [set x : T | U x] ->
  0 <= a -> 0 <= p ->
  Isub Br (fun x => N (Df x) ^+ 2) (a ^+ 2) -> Isub BR (fun x => NY (f x) ^+ 2) (p ^+ 2) ->
  Num.sqrt c * a <= (Num.sqrt M * p) / (rho - r).
Proof.
move=> hM0 hM hStrong hHarm hr hGap hBR ha0 hp0 ha hp.
have hRadius : 0 < rho - r by rewrite subr_gt0.
have hNonneg := mulr_ge0 (sqrtr_ge0 M) hp0.
have hCut t : 0 < t -> t < rho - r ->
    Num.sqrt c * a <= 0 + t * 0 + (Num.sqrt M * p) / t.
  move=> ht htr.
  have [phi [L [hSmooth [_ [hOne [hComp [hSupport [hL [hLt hDL]]]]]]]]] :=
    @elliptic_radius_cutoff_exists R m b r rho t hr ht htr.
  have h := @elliptic_homogeneous_cutoff_estimate R m k U A c M hM0 hM hStrong
    f hHarm b r rho hGap hBR a p ha0 hp0 ha hp phi L hSmooth hOne hComp hSupport hL hDL.
  have hBound : (Num.sqrt M * p) * L <= (Num.sqrt M * p) / t :=
    ler_wpM2l hNonneg (ltW hLt).
  have hReorder : Num.sqrt M * L * p = (Num.sqrt M * p) * L by ring.
  rewrite hReorder in h.
  by rewrite mulr0 !add0r; exact: le_trans h hBound.
have h := @elliptic_weak_radius_limit R (rho-r) (Num.sqrt c * a)
  0 0 (Num.sqrt M * p) hRadius (lexx _) hNonneg hCut.
by move: h; rewrite mulr0 !add0r.
Qed.
End RadiusBound.

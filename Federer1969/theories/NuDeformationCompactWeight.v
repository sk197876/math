(** Federer (1969), 4.2.26, p. 431. On a compact cut away from
    the singular set, the weight in 4.2.2 is bounded by an
    ordinary finite multiple of the mass. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology functions.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct CurrentDomain
  CurrentSpaces CurrentMassSealed CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentRadonSupport
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureUpperIntegralScale MeasureUpperIntegralMonotone
  PartialExtendedOrderLoci PartialFunctionUP SummableRealFunctionUP
  AdmissibleDeformationUP DeformationTheoremMass.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [nu_deformation_compact_weight_bound]: the
    quantitative form of the compact-weight step of Federer
    4.2.2, p. 397 and 4.2.9, p. 407, as used for modular
    flat control on cuts in 4.2.26, p. 431. *)
Lemma nu_deformation_compact_weight_bound (R : realType)
    (h2 : (1 + 1 : R) != 0) n m
    (w : R_n R n -> R)
    (T : @current_space R h2 n setT (fun (x : R_n R n) (_ : True) =>
      norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n))
  x) m)
    (hT : @is_integration_representable_current R h2 n m setT
      (fun (x : R_n R n) (_ : True) =>
        norm_full_domain_interior (inner_norm (@euclidean_inner_productP R
  n)) x) T)
    (c : R) :
  let hU := fun (x : R_n R n) (_ : True) =>
    norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x in
  0 < c -> (forall x, @current_support R h2 n setT hU m T x -> c <= w x) ->
  (@admissible_weight_integral R h2 n w m T hT m <=
    (c^-1 ^+ m)%:E * @CurrentMass.value R h2 n m setT hU T)%E.
Proof.
move=> hU hc hcw.
pose UT := current_domain R n (setT : set (R_n R n)).
pose mu := @NormalisedCurrent.measure R h2 n m setT hU T hT.
have hm := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m setT hU T hT)).
have hOut := @current_radon_outside_support_null R h2 n m setT hU T hT.
have hPow : 0 < c^-1 ^+ m by rewrite exprn_gt0 // invr_gt0.
rewrite -(@deformation_weight_integral_zero R h2 n w m T hT).
rewrite /admissible_weight_integral.
rewrite -(measure_upper_integral_positive_scale hm _ hPow).
apply: (measure_upper_integral_monotone hm).
rewrite /measure_almost_everywhere; apply: (measure_null_subset hm _ hOut).
move=> z hz /= hs; apply: hz.
have hwz : 0 < w (set_val z) := lt_le_trans hc (hcw _ hs).
exists (admissible_weight_power w m (set_val z))%:E.
exists ((c^-1 ^+ m)%:E * (admissible_weight_power w 0 (set_val z))%:E)%E.
split; first exact/real_total_integrand_graph.
split.
  exists (admissible_weight_power w 0 (set_val z))%:E.
  by split=> //; exact/real_total_integrand_graph.
rewrite -EFinM lee_fin /admissible_weight_power expr0 mulr1.
apply: lerXn2r.
- by rewrite nnegrE invr_ge0 ltW.
- by rewrite nnegrE invr_ge0 ltW.
by rewrite lef_pV2 ?posrE //; exact: hcw.
Qed.

(** Federer (1969), 4.2.28, p. 434. The analytic exceptional
    germs occurring in the stratification have zero Hausdorff
    measure in the current degree on a neighbourhood. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  FiniteCoordinates FiniteDualDimension SetGermUP SetGermSealed
  SetGermExistence AnalyticVarietyGermUP AnalyticDepthSealed
  GermVanishingSealed AnalyticLocalFiniteMass HausdorffMeasure
  HausdorffDimensionDrop MeasureBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainStratumGermNull.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_product R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (Topological.clone (real_norm_metric_space hNX) _).
Local Notation IT := (inner_metric_space hB).
Local Notation e := (@coordinate_basis R n).
Local Notation he := (@coordinate_basisP R n).
Local Notation ideal := (@AnalyticSetIdeal.value R X NX hNX 0).
Local Notation depth := (@AnalyticDepth.value R X ip hB n e he (dual_basis he)).
Local Notation germ := (@set_germ XT 0).

(** Source for [analytic_chain_stratum_germ_higher_null]: the
    exceptional S0 and G_i have dimensions below the current
    degree in Federer 4.2.28, p. 434. The local finite mass
    in 3.4.8(13) implies the actual higher-degree nullity. *)
Lemma analytic_chain_stratum_germ_higher_null (Z : set X) k :
  @is_analytic_variety_germ R X NX hNX 0 (germ Z) ->
  (germ Z = germ set0 \/ (depth (ideal (germ Z)) <= k)%N) ->
  exists V : set X, @open XT V /\ V 0 /\
    @hausdorff_measure R IT k.+1 (Z `&` V) = 0%E.
Proof.
move=> hVar [hZero | hk].
- have [V [hV [hV0 eV]]] := (@set_germ_equality_original XT 0 Z set0).1 hZero.
  exists V; split; first exact hV.
  split; first exact hV0.
  by rewrite eV set0I (measure_empty (@hausdorff_measure_is_measure R IT k.+1)).
have [V [hV [hV0 hFinite]]] := @analytic_origin_local_finite_mass R n Z k
  hVar hk.
exists V; split; first exact hV.
split; first exact hV0.
exact: (@hausdorff_finite_mass_higher_degree_zero R IT k k.+1 (Z `&` V)
  (ltnSn k) hFinite).
Qed.
End AnalyticChainStratumGermNull.

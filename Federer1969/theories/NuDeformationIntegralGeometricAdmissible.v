(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    Finite chart weights of the ordinary approximants, boundaries,
    and adjustments give admissibility for the single conjugated
    retraction weight, with the original normalized mass bound. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerMetric CurrentDomain
  CurrentSpaces CurrentBoundary CurrentIntegrationCriterion NormalCurrentsUP
  NormalisedCurrentSealed AdmissibleDeformationUP
  AdmissibleDeformationCurrentFacts
  IntegralGeometricDeformationMap IntegralGeometricDeformationChoice
  CubicalRetraction DeformationTheoremTranslation MeasurePushforward
  NuDeformationTranslationIntegral NuDeformationIntegralGeometricTranslation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricChartAdmissibility.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation UT := (current_domain R n Full).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation normal p := (@is_normal_current R h2 n Full hFull p).
Local Notation rep p :=
  (@is_integration_representable_current R h2 n p Full hFull).
Local Notation mu p T hR :=
  (@NormalisedCurrent.measure R h2 n p Full hFull T hR).
Local Notation bd d := (@current_boundary R h2 n d Full hFull).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Hypotheses (hgK : cancel g gi) (hgiK : cancel gi g).
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Local Notation Phi := (fun x : ET => (integral_geometric_chart g eps x : ET)).
Local Notation v m := (integral_geometric_weight g eps a m).
Local Notation u p :=
  (fun x : X => @cubical_retraction_weight R n p (a + Phi x)).
Local Notation W := (@nu_deformation_weighted_integral R n).
Local Notation var p T hR := (@deformation_variation R h2 n p T hR).
Local Notation wt p T hR := (W (measure_pushforward Phi (var p T hR)) p a).

(** Source for [nu_deformation_integral_geometric_chart_weight]:
    the 4.2.13 chart weight is exactly the one supporting the
    ordinary admissibility and mass estimates in Federer, p. 410. *)
Lemma nu_deformation_integral_geometric_chart_weight p (T : C p)
    (hR : rep p T) :
  (wt p T hR < +oo)%E ->
  mu p T hR [set z : UT | u p (set_val z) = 0] = 0%E /\
  (admissible_weight_integral (u p) hR p <= wt p T hR)%E.
Proof.
move=> hFin.
pose rho := var p T hR.
have [hm hr] := deformation_variation_laws hR.
have [hM [hrI _]] := nu_deformation_integral_geometric_chart_radon
  hg hgi hgK hgiK heps hm hr.
have hI := (nu_deformation_weighted_integral_laws p a hM hrI).1.
have hEq : measure_pushforward Phi rho =
    @integral_geometric_variation R h2 n g eps p T hR by [].
have hI0 := hI.
change (measure_pushforward Phi rho) with
  (measure_pushforward Phi (var p T hR)) in hI0.
rewrite -/rho hEq in hI0.
exact: (integral_geometric_translation_bound hg heps hI0 hFin).
Qed.

(** Source for [nu_deformation_integral_geometric_degree_admissible]:
    the normalized common weight in Federer 4.2.13, p. 410, is
    admissible in both degrees whenever the natural-degree cubical
    weights are integrable, for the inputs to 4.2.26, p. 431. *)
Lemma nu_deformation_integral_geometric_degree_admissible m p (T : C p)
    (hN : normal p T) :
  (0 < n)%N -> (p <= m)%N -> (wt p T hN.1.1 < +oo)%E ->
  is_admissible_degree_current (v m) T /\
  (admissible_weight_integral (v m) hN.1.1 p <=
    (n%:R ^+ p)%:E * wt p T hN.1.1)%E.
Proof.
move=> hn hpm hFin.
have [h0 hA] :=
  (nu_deformation_integral_geometric_chart_weight (hR := hN.1.1) hFin).
have hRaw : is_admissible_degree_current (u p) T.
  split=> // hR'.
  rewrite (Prop_irrelevance hR' hN.1.1); split=> //.
  exact: le_lt_trans hA hFin.
split.
  exact: (integral_geometric_degree_admissible hn hpm hRaw).
apply: le_trans (integral_geometric_weight_integral_le hn hpm h0) _.
apply: lee_wpmul2l hA.
by rewrite lee_fin exprn_ge0 ?ler0n.
Qed.
End NuGeometricChartAdmissibility.

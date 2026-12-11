(** Federer (1969), 4.1.29, p. 387: the class-n separating
    scalar function has a regular value between zero and one, by
    3.4.3, pp. 316–317. The actual critical image has zero H^1,
    whereas every nondegenerate scalar interval has positive H^1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear GrassmannAbbreviations RealNormUP NormMetric
  RealMetricBackground EuclideanInnerProduct InnerNorm HilbertFormCompactness
  NormDifferentialUP NormOpenDomainLaws NormClassOneUP NormRegularity
  LinearRankUP CriticalRankDegreeComparison CriticalValueUpperTheorem
  RealHausdorffMeasure HausdorffMeasure HausdorffClosedCoverAgreement
  HausdorffIsometricBijection RealHausdorffLebesgue
  LebesgueScalarMeasure EuclideanLebesgueBoxes MeasureUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [scalar_norm_hausdorff_one_lebesgue]: H^1=L^1
    on the actual normed scalar target of 3.4.3, used in 4.1.29,
    p. 387. The identity is an isometry to the already proved
    scalar-line case of 2.10.7, p. 175. *)
Lemma scalar_norm_hausdorff_one_lebesgue (R : realType)
    (A : set (real_norm_metric_space (@scalar_absolute_value_norm R))) :
  @hausdorff_measure R (real_norm_metric_space (@scalar_absolute_value_norm R))
    1 A = @lebesgue_scalar_measure R A.
Proof.
pose S := real_norm_metric_space (@scalar_absolute_value_norm R).
pose M := [the metricType R of real_line_metric R].
have hDistance (x y : S) : mdist (x : M) (y : M) = mdist x y by reflexivity.
have hImage := @hausdorff_bijective_isometry_invariance R S M
  (fun x => x) (fun x => x) (fun x => erefl x) (fun x => erefl x)
  hDistance 1 A.
rewrite image_id real_hausdorff_measure_one_lebesgue in hImage.
exact: esym hImage.
Qed.

(** Source for [scalar_class_dimension_regular_value]: the
    regular-value choice in 4.1.29, p. 387. Every prescribed open
    interval contains a value at which the actual scalar differential
    is onto at every point of its fibre. The original differentiability
    threshold is precisely the positive source dimension n. *)
Theorem scalar_class_dimension_regular_value (R : realType) n
    (psi : R_n R n -> R^o) (a b : R) :
  (0 < n)%N -> a < b ->
  norm_class (inner_norm_real_norm (@euclidean_inner_productP R n))
    (@scalar_absolute_value_norm R) setT psi n ->
  exists (D : R_n R n -> Hom (R_n R n) R^o) (r : R),
    is_norm_class_one_field (inner_norm (@euclidean_inner_productP R n))
      (fun t : R^o => `|t|) setT psi D /\
    a < r < b /\
    forall x, psi x = r -> forall y : R, exists z, D x z = y.
Proof.
move=> hN hAB hClass.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose hNR := @scalar_absolute_value_norm R.
pose S := real_norm_metric_space hNR.
have [D hD] := (norm_class_firstP hNX hNR setT psi).1
  (norm_class_lower hN hClass).
pose Z : set X := [set x | forall v, D x v = 0].
have hRank x (hx : Z x) :
    exists L : Hom X R^o,
      has_norm_differential NX (fun t : R^o => `|t|) setT psi x L /\
      exists q, has_linear_rank L q /\ (q <= 0)%N.
  exists (D x); split; first exact: (@norm_class_one_differential R X R^o NX
    (fun t : R^o => `|t|) setT psi D hD x Logic.I).
  exists 0%N; split; last exact: leqnn.
  exact: (linear_rank_zeroP (D x)).2 hx.
have hp := @critical_rank_degree_nonnegative R n 0 n hN.
have hNull := @federer_3_4_3 R n 0 n R^o (fun t : R^o => `|t|)
  hNR setT Z psi hp hN hN
  (fun x _ => @norm_full_domain_interior R X NX x)
  (fun x _ => Logic.I) hClass hRank.
have hNatNonzero : (n%:R : R) != 0 by rewrite pnatr_eq0 -lt0n.
have hDegree : (0%:R + (n-0)%:R/n%:R : R) = (1%N)%:R.
  by rewrite subn0 add0r (divff hNatNonzero).
have hNullNatural : @hausdorff_measure R S 1 (psi @` Z) = 0%E.
  move: hNull; move: hp; rewrite hDegree=> hp.
  by rewrite real_hausdorff_measure_natural.
pose J : set S := `]a,b[.
have hPositive : (0 < @hausdorff_measure R S 1 J)%E.
  by rewrite scalar_norm_hausdorff_one_lebesgue
    (@lebesgue_scalar_open_interval R a b (ltW hAB)) lte_fin subr_gt0.
have hOutside : exists r : S, J r /\ ~ (psi @` Z) r.
  case: (pselect (exists r : S, J r /\ ~ (psi @` Z) r))=> [h|hNone];
    first exact: h.
  exfalso.
  have hSubset : J `<=` psi @` Z.
    move=> r hr; case: (pselect ((psi @` Z) r))=> [hImage|hNot];
      first exact: hImage.
    exfalso; apply: hNone; by exists r.
  have hZero := @measure_null_subset R S (@hausdorff_measure R S 1)
    (@hausdorff_measure_is_measure R S 1) J (psi @` Z) hSubset hNullNatural.
  by move: hPositive; rewrite hZero ltxx.
have [r [hr hNotCritical]] := hOutside.
exists D, r; split; first exact: hD.
split; first by move: hr; rewrite /J /= in_itv /=.
move=> x hValue.
have hNonzero : exists u, D x u != 0.
  case: (pselect (exists u, D x u != 0))=> [h|hNone]; first exact: h.
  exfalso; apply: hNotCritical.
  exists x; last exact: hValue.
  move=> v; case: (eqVneq (D x v) 0)=> [hZero|hNot]; first exact: hZero.
  exfalso; apply: hNone; by exists v.
have [u hu] := hNonzero.
move=> y; exists ((y / D x u) *: u).
rewrite (linZ (hom_linear (D x))).
change (y / D x u * D x u = y).
by rewrite divfK.
Qed.

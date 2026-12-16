(** MK2, Definition 7.2 and Lemma 7.4. The squared exterior norms
    are polynomial and the degree-zero term ensures that the square
    root is evaluated on the positive half-line. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets.
From Federer Require Import Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates EuclideanLinearMaps EuclideanHomInnerCharts EuclideanHomOperator
  EuclideanExteriorGramRank EuclideanExteriorGramAnalytic EuclideanStiefelInnerSplitting
  InnerNorm HilbertFormCompactness InnerExterior InnerExteriorPositivity InnerExteriorLowDegrees InnerExteriorBasis
  OrthonormalFamilies HomInnerCoordinates ExteriorIndices FiniteExteriorPowers FiniteOrdinalBasis
  CurrentZeroDegreeExteriorLaws ExteriorGrading ExteriorMaps ExteriorPowers
  ExteriorAlgebra GradedComponents SimpleZeroDegree
  NormDifferentialUP RealNormUP NormRegularity NormRegularityOperations
  NormClassHigherFiniteSums NormOpenDomainLaws NormAnalyticUP NormAnalyticOperations
  NormAnalyticHigherJet NormAnalyticScalarProducts NormAnalyticLocal NormFiniteLinearBound NormRegularityLinearMaps
  ContinuousMultilinearSealed
  ScalarNormalizationRegularity HomCompositionDeterminant.
From MK2 Require Import AreaIntegrand.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [area_exterior_gram_zero_degree]: MK2, Definition 7.2.
    The degree-zero exterior power is the scalar identity, with squared
    Hilbert norm one. *)
Lemma area_exterior_gram_zero_degree (R : realType) m n
    (L : Hom (R_n R m) (R_n R n)) : euclidean_exterior_gram 0 L = 1.
Proof.
pose h2 := euclidean_two_nonzero R.
pose e := fun i : 'I_#|{:Lambda m 0}| =>
  @finite_e_lambda R m (R_n R m) (@coordinate_basis R m) 0 (enum_val i).
pose hb := finite_ordinal_basis (@finite_e_lambda_basis R m (R_n R m)
  (@coordinate_basis R m) (@coordinate_basisP R m) h2 0).
have ho : orthonormal_family
    (@exterior_inner_form R h2 (R_n R m) (@euclidean_inner_product R m)
      (@euclidean_inner_productP R m) 0) e.
  move=> i j; rewrite /e /finite_e_lambda
    (@exterior_orthonormal_family R h2 (R_n R m) (@euclidean_inner_product R m)
      (@euclidean_inner_productP R m) m (@coordinate_basis R m)
      (@euclidean_coordinate_orthonormal_family R m) 0).
  by rewrite (inj_eq enum_val_inj).
have he i : e i = exterior_zeroth_inclusion (R_n R m) 1.
  apply: val_inj.
  change (component_val (e i) = component_val (exterior_zeroth_inclusion (R_n R m) 1)).
  rewrite /e /finite_e_lambda e_lambdaE (tuple0 (val (enum_val i : Lambda m 0))).
  by rewrite zeroth_inclusion_val /exterior_scalar scale1r /= exterior_word_nil.
rewrite /euclidean_exterior_gram (hom_inner_orthonormal_sum _ _ hb hb ho).
transitivity (\sum_(i : 'I_#|{:Lambda m 0}|) (1 : R)).
  apply: eq_bigr=> i _.
  change (exterior_inner_form h2 (@euclidean_inner_productP R n)
    (exterior_power_map (hom_as_linear L) 0 (e i))
    (exterior_power_map (hom_as_linear L) 0 (e i)) = 1).
  rewrite !he !exterior_power_map_zeroth_scalar exterior_inner_zeroth.
  by rewrite mulr1.
by rewrite sumr_const card_ord card_Lambda bin0 mulr1n.
Qed.

(** Source for [mk2_7_2_area_radicand_positive]: MK2, Definition 7.2.
    The degree-zero summand is one and all remaining terms are nonnegative. *)
Lemma mk2_7_2_area_radicand_positive (R : realType) m n
    (L : Hom (R_n R m) (R_n R n)) :
  0 < \sum_(i : 'I_m.+1) euclidean_exterior_gram (val i) L.
Proof.
rewrite big_ord_recl area_exterior_gram_zero_degree.
apply: ltr_pwDl; first exact: ltr01.
by apply: sumr_ge0=> i _; exact: euclidean_exterior_gram_nonnegative.
Qed.

(** Source for [mk2_7_2_area_integrand_smooth]: smoothness used in the
    proof of MK2 Lemma 7.4. Each term is an actual polynomial of the
    entries of the map, as in Federer 3.2.33. *)
Theorem mk2_7_2_area_integrand_smooth (R : realType) m n :
  norm_class_all_orders (inner_norm_real_norm (@euclidean_hom_inner_productP R m n))
    (scalar_absolute_value_norm R) (fun _ => True) (@mk2_7_2_area_integrand R m n).
Proof.
pose H := Hom (R_n R m) (R_n R n).
pose NX := inner_norm (@euclidean_hom_inner_productP R m n).
pose hNX := inner_norm_real_norm (@euclidean_hom_inner_productP R m n).
pose NO := @euclidean_operator_norm R m n.
pose hNO := @euclidean_operator_norm_is_norm R m n.
pose NS := fun t : R^o => `|t|.
pose hNS := scalar_absolute_value_norm R.
pose S := fun L : H => \sum_(i : 'I_m.+1) euclidean_exterior_gram (val i) L.
have hOpen (L : H) (_ : True) : norm_domain_interior NX (fun _=> True) L.
  exact: norm_full_domain_interior.
have hs : norm_analytic hNO hNS setT S.
  apply: norm_analytic_finite_scalar_sum.
  - move=> L _; exact: norm_full_domain_interior.
  - move=> i; exact: euclidean_exterior_gram_analytic.
move=> k.
have hClass := norm_analytic_class_all_orders hs k.
have hS : norm_class hNX hNS (fun _ => True) S k.
  have hBound : norm_bounded_linear NX NO (hom_of_linear (linear_id H)).
    exact: (norm_finite_linear_bounded hNX hNO
      (@hom_rank_one_baseP R (R_n R m) (R_n R n) m n
        (@coordinate_basis R m) (@coordinate_basisP R m)
        (@coordinate_basis R n) (@coordinate_basisP R n)) _).
  exact: (@norm_class_precompose_linear R H H R^o NX NO NS hNX hNO hNS
    setT S (hom_of_linear (linear_id H)) k hBound hClass).
apply: (@norm_class_open_restriction R H R^o NX NS hNX hNS
  (fun L => True /\ 0 < S L) (fun _ => True) _ k).
- move=> L _; exact: (conj I (mk2_7_2_area_radicand_positive L)).
- exact: hOpen.
exact: (norm_class_composition hS (scalar_square_root_norm_class R k)).
Qed.

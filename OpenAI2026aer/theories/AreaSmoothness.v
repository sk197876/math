(** OpenAI (2026), Corollary 7.5, blueprint ce:constancy.
    Interior regularity for the area equation at small slope. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric InnerNormTopologyAdapters NormDifferentialUP NormRegularity
  NormRegularityOperations CurrentMapDifferential SymmetricForms EllipticSystemForms
  HolderConstant RegularityStatement MeasureSubsetIntegral SummableRealFunctionUP
  NormHigherDifferentialUP NormHigherDifferentialFirst ContinuousMultilinearUP
  ContinuousMultilinearOne ContinuousMultilinearSealed.
From MK2 Require Import AreaIntegrand AreaRegularityBootstrap AreaHessianFormData AreaDirichletEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaEquation.
Variables (R : realType) (m l : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation hH := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm hH).
Local Notation TH := (inner_metric_space hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation D := (@current_map_differential R m l).
Local Notation Phi := (@mk2_7_2_area_integrand R m l).
Local Notation L := (@euclidean_lebesgue_measure R m).

(** Source for [aer_area_equation]: blueprint ce:constancy.
    Test the first derivative of the area integrand against the
    derivative of each compactly supported smooth variation. *)
Definition aer_area_equation (U : set (X m)) (f : E m -> E l) :=
  forall F : X m -> Hom H R^o,
    (forall x, U x -> has_norm_differential NH NS setT Phi (D U f x) (F x)) ->
    forall theta, is_elliptic_system_test U theta ->
      is_measure_subset_integral L U
        (real_total_integrand (fun x => F x (D U theta x))) 0%E.
End AreaEquation.

Section AreaSmoothness.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation hH := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm hH).
Local Notation TH := (inner_metric_space hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation D := (@current_map_differential R m l).
Local Notation Phi := (@mk2_7_2_area_integrand R m l).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation hN := (inner_norm_real_norm hH).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS hN hNS).
(** Source for [aer_area_smoothness]: blueprint ce:constancy,
    last paragraph. Use the modification of the area integrand in
    Kolasiński, Lemmas 7.4 and 7.6, and Federer (1969), 5.2.15(7). *)
Theorem aer_area_smoothness :
  exists eta : R, 0 < eta /\
    forall (U : set (X m)) (f : E m -> E l),
      open U -> norm_class (GN m) (GN l) U f 1%N ->
      (@holder_constant R (X m) TH U (D U f : X m -> TH) (1/2) < +oo)%E ->
      (forall x, U x -> NH (D U f x) <= eta) ->
      aer_area_equation U f -> norm_class_all_orders (GN m) (GN l) U f.
Proof.
have half : 0 < (1/2 : R) <= 1.
  by apply/andP; split; [rewrite divr_gt0 ?ltr0n|rewrite ler_pdivrMr ?ltr0n ?mul1r ?ler1n].
have [eta [G [A [B data]]]] := @mk2_7_6_normalized_area_data R k l (1/2) half.
have bounds := data.1.
have smooth := data.2.1.
have fields := data.2.2.1.
have same := data.2.2.2.1.
have ell := data.2.2.2.2.1.
have near := data.2.2.2.2.2.2.2.2.2.2.1.
have eta0 := (andP bounds).1.
have [Hess hess] :=
  @mk2_7_6_actual_area_hessian_forms_with_slots R k l G A B eta (1/2)
    (ltW eta0) fields same ell near.
have bound := hess.2.2.2.2.1.
have lower := hess.2.2.2.2.2.1.
have slots := hess.2.2.2.2.2.2.2.
pose dG z := continuous_multilinear_one_operator (hZ 1%N) (B 1%N z).
have df z : has_norm_differential NH NS setT G z (dG z).
  exact: (@norm_higher_differential_first R H R^o NH NS hN hNS
    Z ev ZN hZ setT G z (B 1%N z)).1 (fields 1%N z).2.
exists eta; split=> // U f ou cf holder small equation.
apply: (@mk2_7_6_smooth_from_holder_solution R m l G dG Hess (1/2) U f
  (ltn0Sn k) (andP half).1 smooth df _ _ ou cf holder).
- move=> s u; have [L' [dL val]] := slots u.
  exists (L' s); split; first exact: dL.
  move=> v; rewrite val; exact: (elliptic_form_symmetric_bilinear (Hess s)).2.
- move=> s u; apply/andP; split.
  + by move: (lower s u); rewrite {1}(splitr (1:R)) addrK.
  have bd := @elliptic_form_value_bound R H NH hN (Hess s) (1+1/2) (bound s) u u.
  apply: (le_trans (ler_norm _) (le_trans bd _)).
  rewrite -mulrA -expr2 invf_div divr1.
  apply: ler_wpM2r; first exact: sqr_ge0.
  by rewrite -[2](_ : (1+1 : R) = 2) // lerD2l; exact: (andP half).2.
move=> theta test.
apply: (equation (fun x => dG (D U f x)) _ theta test).
move=> x ux; rewrite /dG -(same 1%N _ (small x ux)).
exact: (@norm_higher_differential_first R H R^o NH NS hN hNS
  Z ev ZN hZ setT Phi _ _).1 (fields 1%N _).1.
Qed.
End AreaSmoothness.

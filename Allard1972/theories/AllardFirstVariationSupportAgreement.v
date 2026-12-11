(** Allard (1972), 4.10(1), printed pp. 441–442, and the proof of 4.6(1),
    p. 438; blueprint al:4.10(1) and al:4.6(1). The first variation δV(g)
    of a varifold V in R^n depends only on the values of the test field g
    near spt ‖V‖. The proof of 4.10(1) modifies a field away from
    spt ‖V‖ by a cut-off and uses this invariance. Supporting module for
    4.10(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm HilbertFormCompactness Hom RealNormUP NormDifferentialUP NormClassOneUP
  NormDifferentialLocal NormDifferentialDirectional MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureSupport RadonSupport MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralAlmostEquality PartialFunctionUP
  SummableRealFunctionUP Bilinear InnerProductUP HomInner NormRegularity
  NormRegularityOperations NormRegularityBilinear MeasureAlmostUP
  NormDifferentialScalarProduct.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology
  AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationScalarProduct
  AllardRadialSmoothLocalisation AllardZeroSetTangency AllardZeroSetTangencyOpen.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section FirstVariationSupportAgreement.
Variable R : realType.
Variables n k : nat.
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation hAbs := (scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation dvi := (@simplified_first_variation_integrand R n k).
Local Notation spt_weight V := (measure_support (varifold_weight V)).

(** Source for [test_field_open_agreement]: Federer 3.1.1, p. 209: two
    maps which agree on an open set have the same differential at its
    points. Supporting lemma. *)
Lemma test_field_open_agreement (g1 g2 : E -> E) (Dg1 Dg2 : E -> Hom E E)
    (O : set X) :
  open O -> is_first_variation_test_field setT g1 Dg1 ->
  is_first_variation_test_field setT g2 Dg2 ->
  (forall x, O x -> g1 x = g2 x) -> forall x, O x -> Dg1 x = Dg2 x.
Proof.
move=> open_O test_g1 test_g2 agree x Ox.
have interior_x := open_norm_domain_interior open_O Ox.
have diff1 := norm_differential_restrict (fun _ _ => I) interior_x
  (test_field_differential test_g1 x).
have diff2 := norm_differential_restrict (fun _ _ => I) interior_x
  (test_field_differential test_g2 x).
apply: (norm_differential_unique hN hN _ diff2).
exact: (norm_differential_domain_agreement hN agree diff1).
Qed.

(** Source for [varifold_support_almost_everywhere]: Allard 3.1, p. 429,
    and Federer 2.2.1, p. 60: V almost all (x, S) satisfy
    x ∈ spt ‖V‖. Supporting lemma. *)
Lemma varifold_support_almost_everywhere (V : set GB -> \bar R) :
  is_varifold V -> measure_almost_everywhere V [set z : GB | spt_weight V z.1].
Proof.
move=> varifold_V.
have [measure_weight radon_weight] := allard_3_1 varifold_V.
have null := radon_support_complement_null measure_weight radon_weight.
by rewrite varifold_weightE in null.
Qed.

(** Source for [first_variation_support_agreement]: Allard 4.2(1),
    p. 434: δV(g) = ∫ Dg(x) • S dV(x, S) depends only on Dg on spt ‖V‖.
    Supporting lemma. *)
Lemma first_variation_support_agreement (V : set GB -> \bar R) (g1 g2 : E -> E)
    (Dg1 Dg2 : E -> Hom E E) :
  is_varifold V -> is_first_variation_test_field setT g1 Dg1 ->
  is_first_variation_test_field setT g2 Dg2 ->
  (forall x, spt_weight V x -> Dg1 x = Dg2 x) ->
  first_variation V Dg1 = first_variation V Dg2.
Proof.
move=> varifold_V test_g1 test_g2 agree.
have [measure_V _] := varifold_V.
have integral1 := first_variation_integral varifold_V test_g1.
have integral2 := first_variation_integral varifold_V test_g2.
rewrite /has_simplified_first_variation_value in integral1 integral2.
have integral12 : is_measure_integral V (real_total_integrand (dvi Dg2))
    (first_variation V Dg1)%:E.
  apply: (measure_integral_almost_equal measure_V integral1).
  apply: (measure_almost_everywhere_mono measure_V _
    (varifold_support_almost_everywhere varifold_V))=> z spt_z.
  exists (dvi Dg1 z)%:E; split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph.
  by rewrite /simplified_first_variation_integrand (agree _ spt_z).
have := measure_integral_unique integral12 integral2.
by move=> [].
Qed.

(** Source for [first_variation_open_support_agreement]: Allard 4.10(1),
    pp. 441–442, the modification “away from spt ‖V‖” in the proof:
    if g1 = g2 on an open set containing spt ‖V‖, then
    δV(g1) = δV(g2). Supporting lemma. *)
Lemma first_variation_open_support_agreement (V : set GB -> \bar R)
    (g1 g2 : E -> E) (Dg1 Dg2 : E -> Hom E E) (O : set X) :
  is_varifold V -> is_first_variation_test_field setT g1 Dg1 ->
  is_first_variation_test_field setT g2 Dg2 -> open O -> spt_weight V `<=` O ->
  (forall x, O x -> g1 x = g2 x) ->
  first_variation V Dg1 = first_variation V Dg2.
Proof.
move=> varifold_V test_g1 test_g2 open_O spt_O agree.
apply: (first_variation_support_agreement varifold_V test_g1 test_g2)=> x spt_x.
exact: (test_field_open_agreement open_O test_g1 test_g2 agree (spt_O x spt_x)).
Qed.

(** Source for [first_variation_scalar_multiple]: Allard 4.10(1),
    pp. 441–442, first display of the proof: if ψ is smooth on an open
    set O containing spt ‖V‖ ∩ spt g, then
      ∫ ψ(x) g(x) • η(V; x) d‖δV‖ x
        = ∫ ψ(x) Dg(x) • S + Dψ(x)(S(g(x))) dV(x, S),
    both integrals existing; the field ψ g is modified away from
    spt ‖V‖ by a cut-off, which changes neither side. Supporting lemma. *)
Lemma first_variation_scalar_multiple (V : set GB -> \bar R) (eta : E -> E)
    (g : E -> E) (Dg : E -> Hom E E) (psi : E -> R^o) (Dpsi : E -> Hom E R^o)
    (O : set X) :
  is_varifold V ->
  (forall g' Dg', is_first_variation_test_field setT g' Dg' ->
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x => dot (g' x) (eta x))) (first_variation V Dg')%:E) ->
  is_first_variation_test_field setT g Dg -> open O ->
  spt_weight V `&` closure [set y : X | g y <> 0] `<=` O ->
  norm_class_all_orders hN hAbs O psi ->
  (forall x, O x -> has_norm_differential N abs O psi x (Dpsi x)) ->
  exists a : R,
    is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x => psi x * dot (g x) (eta x))) a%:E /\
    is_measure_integral V
      (real_total_integrand (fun z : GB =>
        psi z.1 * dvi Dg z + Dpsi z.1 ((set_val z.2 : Hom E E) (g z.1)))) a%:E.
Proof.
move=> varifold_V rep test_g open_O K_O class_psi diff_psi.
have [measure_V _] := varifold_V.
pose Sg := closure [set y : X | g y <> 0].
have compact_K : compact (spt_weight V `&` Sg).
  rewrite setIC; apply: compact_closedI; last exact: measure_support_closed.
  exact: (test_field_support_compact test_g).
have [zeta [Dzeta [H [K' [M [[open_H [K_H one_H]] [compact_K' [K'_O off_K']]
    _ [class_zeta diff_zeta] _]]]]]] :=
  @allard_radial_smooth_localisation R n O _ open_O compact_K K_O.
pose chi x : R^o := zeta x * psi x.
have class_chi_O : norm_class_all_orders hN hAbs O chi.
  move=> j; apply: (norm_class_scalar_product (hNY := hAbs)); last exact: class_psi j.
  apply: (norm_class_open_restriction (fun _ _ => I)); last exact: class_zeta j.
  by move=> x Ox; exact: open_norm_domain_interior open_O Ox.
have closed_K' : closed K' := compact_closed (@metric_hausdorff R X) compact_K'.
have spt_chi : closure [set x : X | chi x != 0] `<=` O.
  move=> x hx; apply: K'_O.
  have sub : [set x : X | chi x != 0] `<=` K'.
    move=> y chi_y; apply: contrapT=> off_y; move: chi_y.
    by rewrite /chi /= (off_K' y off_y).1 mul0r eqxx.
  by have := closureS sub hx; rewrite -((closure_id K').1 closed_K').
have class_chi := test_function_zero_extension_class open_O class_chi_O spt_chi.
have [Dchi field_chi] := (norm_class_firstP hN hAbs setT chi).1 (class_chi 1%N).
have diff_chi x : has_norm_differential N abs setT chi x (Dchi x).
  exact: (norm_class_one_differential (a := x) field_chi I).
have open_HO : open (H `&` O) := openI open_H open_O.
have Dchi_Dpsi x : (H `&` O) x -> Dchi x = Dpsi x.
  move=> HOx; have interior_x := open_norm_domain_interior open_HO HOx.
  apply: (norm_differential_unique hN hAbs
    (norm_differential_restrict (fun _ _ => I) interior_x (diff_chi x))).
  apply: (norm_differential_domain_agreement (f := psi) hN).
    by move=> y [Hy _]; rewrite /chi one_H // mul1r.
  exact: (norm_differential_restrict (fun y => @proj2 _ _) interior_x (diff_psi x HOx.2)).
have test_chig := test_field_product class_chi diff_chi test_g.
exists (first_variation V (fun x =>
  scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x))).
have on_spt x : spt_weight V x -> Sg x -> chi x = psi x /\ Dchi x = Dpsi x.
  move=> spt_x Sg_x; have Hx : H x := K_H x (conj spt_x Sg_x).
  split; first by rewrite /chi one_H // mul1r.
  exact: Dchi_Dpsi (conj Hx (K_O x (conj spt_x Sg_x))).
have off_spt x : ~ Sg x -> g x = 0 /\ Dg x = 0.
  move=> off_x; split; last exact: (test_field_differential_support test_g off_x).
  by apply: contrapT=> gx; apply: off_x; exact: subset_closure.
split.
- have measure_var := total_first_variation_is_measure varifold_V.
  apply: (measure_integral_almost_equal measure_var (rep _ _ test_chig)).
  apply: (measure_almost_everywhere_mono measure_var _
    (total_first_variation_support_null varifold_V))=> x spt_x.
  exists (dot (chi x *: g x) (eta x))%:E.
  split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (_%:E).
  rewrite (bilZl (inner_bilinear P)).
  case: (pselect (Sg x))=> [Sg_x|off_x].
    by rewrite (on_spt x spt_x Sg_x).1.
  rewrite (off_spt x off_x).1 (bil0l (inner_bilinear P)) mulr0.
  by symmetry; exact: mulr0.
- have integral := first_variation_integral varifold_V test_chig.
  rewrite /has_simplified_first_variation_value in integral.
  apply: (measure_integral_almost_equal measure_V integral).
  apply: (measure_almost_everywhere_mono measure_V _
    (varifold_support_almost_everywhere varifold_V))=> z spt_z.
  exists (dvi (fun x =>
    scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x)) z)%:E.
  split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (_%:E).
  rewrite (@allard_first_variation_scalar_product_integrand R n k chi g Dchi Dg z).
  case: (pselect (Sg z.1))=> [Sg_z|off_z].
    by have [-> ->] := on_spt z.1 spt_z Sg_z.
  have [g0 Dg0] := off_spt z.1 off_z.
  rewrite g0 !linear0.
  have -> : dvi Dg z = 0.
    rewrite /simplified_first_variation_integrand Dg0.
    exact: (bil0l (inner_bilinear (hom_inner_productP _ _ _))).
  by rewrite !mulr0.
Qed.

End FirstVariationSupportAgreement.

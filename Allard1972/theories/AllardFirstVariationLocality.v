(** Allard (1972), 4.2, pp. 434–435. The local first variation
    of a varifold depends on its restriction to the open
    set. A test supported in that set has its derivative
    supported there too. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerProductUP Bilinear Hom HomInner
  MeasureRestriction PartialFunctionUP PartialZeroExtension ExtendedRealOrderTopology MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence RestrictedIntegralIdentity
  SummableRealFunctionUP RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation
  AllardFirstVariationFunctional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardFirstVariationLocality.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (V W : set GB -> \bar R) (G : set X).
Hypotheses (is_V : is_varifold V) (is_W : is_varifold W) (open_G : open G).
Local Notation C := (pi @^-1` G).
Hypothesis same_on_G : forall A, A `<=` C -> V A = W A.

Lemma allard_first_variation_test_locality g Dg :
  first_variation_admissible G g Dg -> first_variation V Dg = first_variation W Dg.
Proof.
move=> [test_g support_g _].
pose f := real_total_integrand (@simplified_first_variation_integrand R n k Dg).
have open_C : open C.
  exact: ((continuousP pi).1 (@grassmann_bundle_point_continuous R n k) G open_G).
have measurable_V := radon_open_measurable (varifold_radon is_V) open_C.
have measurable_W := radon_open_measurable (varifold_radon is_W) open_C.
have graph z v : partial_function_graph f z v <->
    partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) C f) z v.
  have [inside|outside] := pselect (C z).
  - exact: iff_sym (@partial_function_zero_extension_on GB (extended_real_line R)
      0 C f z v inside).
  - have h : Dg z.1 = 0.
      apply: (test_field_differential_support test_g)=> hs.
      exact: outside (support_g _ hs).
    symmetry; rewrite (@partial_function_zero_extension_off GB (extended_real_line R)
      0 C f z v outside) /f
      real_total_integrand_graph /simplified_first_variation_integrand h.
    by rewrite (bil0l (inner_bilinear (hom_inner_productP P P (@coordinate_basisP R n)))).
have integral_V := measure_integral_graph_equivalent graph (first_variation_integral is_V test_g).
have integral_W := measure_integral_graph_equivalent graph (first_variation_integral is_W test_g).
have local_V := (@restricted_integral_zero_extension_iff R GB V (varifold_measure is_V)
  C f _ measurable_V).2 integral_V.
have local_W := (@restricted_integral_zero_extension_iff R GB W (varifold_measure is_W)
  C f _ measurable_W).2 integral_W.
have equal_restrictions : measure_restrict V C = measure_restrict W C.
  by apply: funext=> A; apply: same_on_G=> z [hz _].
rewrite equal_restrictions in local_V.
by apply: EFin_inj; exact: measure_integral_unique local_V local_W.
Qed.

Theorem allard_first_variation_locality (A : set X) :
  A `<=` G -> total_first_variation V A = total_first_variation W A.
Proof.
move=> sub_A.
have same_mass H : H `<=` G -> first_variation_open_mass V H = first_variation_open_mass W H.
  move=> sub_H.
  have same_values : [set a | exists g Dg, first_variation_admissible H g Dg /\
      a = (first_variation V Dg)%:E] =
    [set a | exists g Dg, first_variation_admissible H g Dg /\
      a = (first_variation W Dg)%:E].
    apply/seteqP; split=> a [g [Dg [admissible ->]]];
      have [test_g support_g bound_g] := admissible;
      have in_G : first_variation_admissible G g Dg :=
        And3 test_g (subset_trans support_g sub_H) bound_g;
      by exists g, Dg; split=> //; rewrite (allard_first_variation_test_locality in_G).
  by rewrite /first_variation_open_mass same_values.
apply/eqP; rewrite eq_le; apply/andP; split;
  rewrite {2}/total_first_variation; apply: le_ereal_inf_tmp=> a [H [open_H sub_H ->]].
- have open_HG : open (H `&` G) := openI open_H open_G.
  have sub_HG : A `<=` H `&` G by move=> x hx; split; [exact: sub_H | exact: sub_A].
  apply: le_trans (@first_variation_open_mass_mono R n k W (H `&` G) H (fun x hx => hx.1)).
  rewrite -(same_mass (H `&` G) (fun x hx => hx.2)) -total_first_variation_open //.
  exact: total_first_variation_mono sub_HG.
- have open_HG : open (H `&` G) := openI open_H open_G.
  have sub_HG : A `<=` H `&` G by move=> x hx; split; [exact: sub_H | exact: sub_A].
  apply: le_trans (@first_variation_open_mass_mono R n k V (H `&` G) H (fun x hx => hx.1)).
  rewrite (same_mass (H `&` G) (fun x hx => hx.2)) -total_first_variation_open //.
  exact: total_first_variation_mono sub_HG.
Qed.

End AllardFirstVariationLocality.

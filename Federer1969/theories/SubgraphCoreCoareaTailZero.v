(** Federer (1969), 4.5.9 (3), p. 494, in ambient degree one.
    A locally rectifiable zero-current of mass below one vanishes.
    Integer point germs and bounded test functions give the unit gap. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingZero CurrentSpaces CurrentDensityUP CurrentDirac CurrentEvaluation
  CurrentPointEvaluation
  CurrentSupportExtensionality CurrentSupportAgreement CurrentSupportGeometry
  CurrentZeroCovectorMaps CurrentGlobalComassSealed CurrentGlobalComassBound
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentBoundedNeighbourhoodTest
  IntegralCurrentClassesUP LocallyRectifiableZeroPoint SmoothCompactSet
  VitaliNonmeasurableSet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_coarea_tail_zero_degree_gap]: the
    unit bound on nonzero integral point boundaries in Federer
    4.5.9, p. 492, used for the degree-one case of (3), p. 494.
    The point-germ argument also applies without compact support. *)
Lemma subgraph_core_coarea_tail_zero_degree_gap (R : realType)
    (h2 : (1 + 1 : R) != 0) n
    (P : @full_current_space R h2 n 0) :
  @is_locally_rectifiable_current R h2 n setT
    (fun x _ => @norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) 0 P ->
  (@CurrentMass.value R h2 n 0 setT
    (fun x _ => @norm_full_domain_interior R (R_n R n)
      (inner_norm (@euclidean_inner_productP R n)) x) P < 1)%E -> P = 0.
Proof.
move=> hP hMass.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose EZ := real_norm_metric_space hX.
pose W : set X := setT.
pose hW := fun x (_ : W x) => @norm_full_domain_interior R X NX x.
pose C := @current_space R h2 n W hW 0.
pose ev := @current_test_value R h2 n W hW 0.
pose cv := @current_value R h2 n W hW 0.
pose spt := @current_support R h2 n W hW 0.
apply: (@current_empty_support_iff_zero R h2 n 0 W hW P).1 => x hx.
have hNear := @locally_rectifiable_zero_near_dirac R h2 n W hW P x W
  hP (@openT EZ) I (fun _ hxW => hxW).
have [O [k [hO [hxO [hOW hGerm]]]]] := hNear.
pose K := @smooth_compact_singleton R X NX hX W x I.
have hKO : smooth_compact_carrier K `<=` O by move=> y ->.
have [gamma [hGamma [hRange hOne]]] :=
  @current_bounded_neighbourhood_test_exists R h2 n K O hO hKO.
have hUnit : (@CurrentGlobalComass.value R h2 n 0 W (ev gamma) <= 1)%E.
  apply: (@current_global_comass_bound R h2 n 0 W (ev gamma) 1).2.
  move=> y _; rewrite current_zero_form_coefficient_norm.
  by rewrite ger0_norm; [exact: (andP (hRange y)).2|exact: (andP (hRange y)).1].
pose D := @dirac_current R h2 n W hW x.
have hDiff := @current_test_disjoint_support_zero R h2 n 0 W hW
  (P - k%:~R *: D) gamma (fun y hy hs => (hGerm y hy).2 (hGamma y hs)).
rewrite linearB in hDiff.
change (cv P gamma - cv (k%:~R *: D) gamma = 0) in hDiff.
have e : cv (k%:~R *: D) gamma = k%:~R.
  rewrite current_value_scale /D /cv dirac_current_evaluation.
  by rewrite (hOne x (erefl x)) zero_formK mulr1.
have hA : cv P gamma = k%:~R by move/eqP: hDiff; rewrite e subr_eq0=> /eqP.
have hh := le_lt_trans (@current_mass_unit_absolute R h2 n 0 W hW
  P gamma hUnit) hMass.
rewrite lte_fin hA in hh.
have hK0 : (k%:~R : R) = 0.
  apply: real_integers_small hh; by exists k.
rewrite hK0 scale0r subr0 in hGerm.
exact: (hGerm x hx).2 hxO.
Qed.

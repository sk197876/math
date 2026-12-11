(** Giusti (2003), Proposition 10.1 and Theorem 10.3. Apply the
    signed volume equation to the smooth squared-cutoff tests and
    pass to the test built from the weak solution itself. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP
  NormRegularity CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit EllipticSystemForms SymmetricForms SymmetricOperatorNorm RealMetricBackground BorelFunctionUP.
From Giusti2003 Require Import BoundaryPrincipalEnergy TangentialDifferenceTest BoundaryVolumeWeakTestPassage TangentialPatchTest.
From Giusti2003 Require Import BoundarySquaredCutoffApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryActualVolumeTest.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation Mf T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation MY f a := (Mf YT f /\ I (SqY f) a).
Local Notation MH f a := (Mf HT f /\ I (SqH f) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation D f := (@current_map_differential R n.+1 k setT f).
Variables (e : X) (t : R).
Hypotheses (hE : normal e = 0) (he : NX e <= 1) (ht : t != 0).
Hypotheses (hHalf : measure_measurable Leb half) (hSepY : is_separable_normed_space GY)
  (hSepH : is_separable_normed_space GH).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hInf : norm_class_all_orders GX GS half eta)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Variables (P K : set E).
Hypotheses (hP : forall x, P x -> norm_domain_interior NX P x)
  (hPH : P `<=` half) (hK : closed K)
  (hOff : forall x, ~ K x -> eta x = 0)
  (hInside : forall x, half x -> (K x \/ K (x+(-t)*:e)) -> P x).
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation B f := (difference_quotient_dir f e (-t)).
Local Notation Z f := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q f x)) (J x)).
Local Notation G f F := (@giusti_10_1_squared_cutoff_gradient R E H eta (Q F) (Z f)).
Local Notation test f := (giusti_10_3_tangential_test e eta f t).
Variables (A : X -> S_m H R^o 2) (u g : X -> Y) (Du : X -> H).
Variable M : R.
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => `|z|)).
Hypotheses (hAB : forall p q, is_borel_function (fun x : E => (elliptic_form_value (A x) p q : RT)))
  (hM : 0 < M) (hA : forall x, (op (A x) <= M%:E)%E).
Local Notation load f := (fun x => dotY (g x) (f x)).
Local Notation pair F := (fun x => elliptic_form_value (A x) (Du x) (F x)).
Hypothesis hWeak : forall theta, is_elliptic_system_test P theta ->
  exists s, I (load theta) s /\ I (pair (D theta)) s.

Theorem giusti_10_3_actual_volume_tangential_test (u_j : nat -> X -> Y)
    a b g0 (a_j b_j : nat -> R) :
  (forall j, is_elliptic_system_test half (u_j j)) ->
  MY u a -> MH Du b -> MY g g0 ->
  (forall j, MY (fun x => u_j j x-u x) (a_j j)) ->
  (forall j, MH (fun x => D (u_j j) x-Du x) (b_j j)) ->
  Lim a_j -> Lim b_j ->
  Mf HT (G u Du) /\
  (forall s, I (SqH (G u Du)) s -> exists c, MY (test u) c /\ c <= s) /\
  (forall s, I (load (test u)) s -> I (pair (B (G u Du))) s).
Proof.
move=> huj hu hDu hg hE0 hE1 hLA hLB.
have [c [d [q [hD0 [hc [hcd [hQ [p_j [q_j [hp [hq [hLp hLq]]]]]]]]]]]] :=
  @giusti_10_3_squared_cutoff_test_approximation R n k e t hE he ht hHalf hSepY hSepH
    eta J L hEta hInf hL hEtaB hJ u Du u_j a b a_j b_j huj hu hDu hE0 hE1 hLA hLB.
have hTest j : is_elliptic_system_test P (test (u_j j)).
  exact: (@giusti_10_3_tangential_smooth_test_on_patch R n k e t hE eta P K (u_j j)
    hP hPH hK hOff hInside (huj j) hInf).
have [r [hr hR]] := @giusti_10_3_volume_test_passage R n.+1 k half A Du g hAB M hM hA
  (test u) (B (G u Du)) (fun j => test (u_j j)) (fun j => D (test (u_j j)))
  b g0 c q p_j q_j hDu.1 hDu.2 hg.1 hg.2 hc.1 hc.2 hQ.1 hQ.2 hp hq hLp hLq
  (fun j => hWeak (hTest j)).
split; first exact: hD0.1.
split.
- move=> s hs.
  have eS := EFin_inj (measure_integral_unique hs hD0.2).
  by exists c; rewrite eS.
move=> s hs.
by rewrite (EFin_inj (measure_integral_unique hs hr)).
Qed.
End BoundaryActualVolumeTest.

(** Giusti (2003), section 10.2, (10.35).
    The compact zero-trace approximants transform with the
    comparison solution. The two error moments retain their
    convergence under the fixed amplitude and volume factors. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormInequalities Hom HilbertFormCompactness
  NormDifferentialUP EllipticSystemForms EllipticTestExtension CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP MeasurableAlmostModification
  ExtendedRealOrderLimit RealScalarOrderLimits.
From Giusti2003 Require Import BoundaryHomothetyTest.
From Giusti2003 Require Import InteriorHomothetyMoments.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHomothetyApproximation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Variable t : R.
Hypothesis ht : 0 < t.
Local Notation tau := (fun x : E => (t*:x : E)).
Local Notation scale := ((t^+m)^-1).
Variable U : set E.
Local Notation P := (tau @^-1` U).
Hypothesis hP : forall x, P x -> norm_domain_interior NX P x.
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation D W f := (@current_map_differential R m k W f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).

Theorem giusti_10_35_dilated_dirichlet_approximation
    (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y) (a b : nat -> R) :
  (forall j, is_elliptic_system_test U (theta j)) ->
  (forall j, MY U (fun x => theta j x-u x) (a j)) ->
  (forall j, MH U (fun x => D U (theta j) x-F x) (b j)) ->
  Lim a -> Lim b ->
  let v x := t^-1*:u (tau x) in let G x := F (tau x) in
  let psi j x := t^-1*:theta j (tau x) in
  let a' j := ((t^-1)^+2*scale)*a j in let b' j := scale*b j in
  (forall j, is_elliptic_system_test P (psi j)) /\
  (forall j, MY P (fun x => psi j x-v x) (a' j)) /\
  (forall j, MH P (fun x => D P (psi j) x-G x) (b' j)) /\ Lim a' /\ Lim b'.
Proof.
move=> ht0 ha hb hLa hLb v G psi a' b'.
have hTest j := @giusti_10_7_dilation_test R m k t ht U (theta j) hP (ht0 j).
split; first by move=> j; exact: (hTest j).1.
split.
- move=> j.
  have h := @giusti_10_35_dilated_quadratic_moment R n t ht U Y _ hY _ (a j) t^-1 (ha j).
  have e0 : (fun x => t^-1*:(theta j (tau x)-u (tau x))) = fun x => psi j x-v x.
    by apply: funext=> x; rewrite /psi /v scalerBr.
  have e1 : (t^-1)^+2*(scale*a j)=a' j by rewrite /a' mulrA.
  have e2 := congr1 (fun f : E -> Y => fun x => (NY (f x))^+2) e0.
  by rewrite e0 e1 e2 in h.
split.
- move=> j.
  have h := @giusti_10_35_dilated_quadratic_moment R n t ht U H _ hH _ (b j) 1 (hb j).
  have e0 : (fun x => (1:R)*:(D U (theta j) (tau x)-F (tau x))) =
      fun x => D U (theta j) (tau x)-G x by apply: funext=> x; rewrite /G scale1r.
  have e2 := congr1 (fun f : E -> H => fun x => (NH (f x))^+2) e0.
  rewrite e0 e2 expr1n mul1r in h.
  have [hU _] := @elliptic_test_restricted_gradient R m k U (theta j) (ht0 j).
  have [hP0 _] := @elliptic_test_restricted_gradient R m k P (psi j) (hTest j).1.
  have same x (hx : P x) : D U (theta j) (tau x) = D P (psi j) x.
    have hxU : U (tau x) := hx.
    by rewrite -(@hU (tau x) hxU) -(@hP0 x hx) (hTest j).2.
  have hAE := @measure_restrict_almost_everywhere_set R E Leb hLeb P.
  split.
  + apply: (@measurable_function_almost_equal R E HT (mu P) (hm P) _ _ h.1).
    apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _ hAE)=> x hx.
    exists (D P (psi j) x-G x); split; last by [].
    by change (D U (theta j) (tau x)-G x=D P (psi j) x-G x); rewrite same.
  apply: (@measure_integral_almost_equal R E (mu P) (hm P) _ _ _ h.2).
  apply: (@measure_almost_everywhere_mono R E (mu P) (hm P) _ _ _ hAE)=> x hx.
  exists ((NH (D P (psi j) x-G x))^+2)%:E.
  by rewrite !real_total_integrand_graph same.
split.
- have h := @real_scalar_order_limit R _ 0 ((t^-1)^+2*scale) hLa.
  by rewrite mulr0 in h.
have h := @real_scalar_order_limit R _ 0 scale hLb.
by rewrite mulr0 in h.
Qed.
End InteriorHomothetyApproximation.

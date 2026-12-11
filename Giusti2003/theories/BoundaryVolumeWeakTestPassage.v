(** Giusti (2003), Proposition 10.1 and Theorem 10.3, pp. 350–352.
    Pass the two signed pairings of the volume equation (10.61)
    to the weak tangential test using quadratic convergence. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness
  PartialFunctionBasic MeasurableFunctionUP MeasurableGraphEquivalence SummableRealFunctionUP
  ExtendedRealOrderTopology ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum VectorDaniellPairingMeasurability RadialHolderExtensionPolar
  MeasureLpNorm EllipticL2 EllipticPartialEnergy SymmetricForms SymmetricOperatorNorm EllipticSystemForms
  RealMetricBackground BorelFunctionUP.
From Giusti2003 Require Import BoundaryEnergyPassage DirichletVolumeLoadPassage.
From Giusti2003 Require Import BoundaryCoefficientMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumeWeakTestPassage.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation NY := (inner_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation YT := (inner_metric_space hY).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R)).
Variable U : set E.
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation MH f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation MY f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation Hf f := (partial_function_total (f : E -> HN)).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation Lim z a := (extended_order_limit (fun j => (z j)%:E) a%:E).
Variables (A : X -> S_m H R^o 2) (Du : X -> H) (g : X -> Y).
Hypothesis hAB : forall p q, is_borel_function (fun x : E => (elliptic_form_value (A x) p q : RT)).
Variable M : R.
Hypotheses (hM : 0 < M) (hA : forall x, (op (A x) <= M%:E)%E).
Local Notation ep P := (fun x => elliptic_form_value (A x) (Du x) (P x)).
Local Notation vp v := (fun x => dotY (g x) (v x)).

Theorem giusti_10_3_volume_test_passage (theta : X -> Y) (Dtheta : X -> H)
    (theta_j : nat -> X -> Y) (D_j : nat -> X -> H) (a b c d : R) (a_j b_j : nat -> R) :
  MH Du -> I (SqH Du) a -> MY g -> I (SqY g) b ->
  MY theta -> I (SqY theta) c -> MH Dtheta -> I (SqH Dtheta) d ->
  (forall j, MY (fun x => theta_j j x-theta x) /\ I (SqY (fun x => theta_j j x-theta x)) (a_j j)) ->
  (forall j, MH (fun x => D_j j x-Dtheta x) /\ I (SqH (fun x => D_j j x-Dtheta x)) (b_j j)) ->
  Lim a_j 0 -> Lim b_j 0 ->
  (forall j, exists s, I (vp (theta_j j)) s /\ I (ep (D_j j)) s) ->
  exists s, I (vp theta) s /\ I (ep Dtheta) s.
Proof.
move=> hDu ha hg hb ht hc hDt hd hVal hGrad hLa hLb hTest.
have [r hr] := choice hTest.
have nonneg (V : lmodType R) (B : V -> V -> R) (hB : is_inner_product B) (f : E -> V) s :
    I (fun x => (inner_norm hB (f x))^+2) s -> 0 <= s.
  move=> hs.
  have h := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (inner_norm hB (f x))) hs.
  by rewrite lee_fin in h.
have hMeas (P : X -> H) (hP : MH P) :
    is_measure_measurable_function mu (elliptic_partial_energy_integrand A (Hf Du) (Hf P)).
  have h := @giusti_10_3_chart_total_pairing_measurable R m k A hAB U Du P hDu hP.
  apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ h)=> x z.
  rewrite real_total_integrand_graph elliptic_partial_energy_integrand_graph; split.
  - by move=> hz; exists (Du x),(P x).
  by move=> [p [q [<- [<- ->]]]].
have hAL2 := @giusti_quadratic_mean_norm R E H dotH hH mu hm Du a (nonneg H dotH hH Du a ha) hDu ha.
have hDL2 := @giusti_quadratic_mean_norm R E H dotH hH mu hm Dtheta d (nonneg H dotH hH Dtheta d hd) hDt hd.
have [s [hs hLs]] := @giusti_10_3_weak_energy_passage R E H dotH hH mu hm A M hM hA
  Du Dtheta D_j (Num.sqrt a) (Num.sqrt d) b_j r
  (elliptic_inner_norm_measurable hm hDu) (elliptic_inner_norm_measurable hm hDt)
  (hMeas Dtheta hDt) hAL2 hDL2
  (fun j => (hGrad j).1) (fun j => hMeas _ (hGrad j).1)
  (fun j => conj (nonneg H dotH hH _ _ (hGrad j).2) (hGrad j).2) hLb (fun j => (hr j).2).
have [t [htI [_ hLt]]] := @giusti_10_62_volume_load_passage R E Y dotY hY
  k (@coordinate_basis R k) (@coordinate_basisP R k) mu hm g theta theta_j b c a_j r
  hg ht hb hc (fun j => conj (hVal j).1 (conj (nonneg Y dotY hY _ _ (hVal j).2) (hVal j).2))
  hLa (fun j => (hr j).1).
have e : s=t := EFin_inj (@extended_order_limit_unique R _ _ _ hLs hLt).
exists t; split=> //.
by rewrite -e.
Qed.
End BoundaryVolumeWeakTestPassage.

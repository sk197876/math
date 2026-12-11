(** Giusti (2003), section 10.2, equations (10.19)–(10.20).
    Multiplication by one smooth cutoff is continuous on the actual
    value and gradient coordinates of the quadratic test closure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormedTopology Hom RealNormUP
  NormHigherCurveDerivativeUP NormDifferentialUP NormClassOneUP MeasureUP MeasureRestriction MeasureIntegralUP
  SummableRealFunctionUP PartialFunctionBasic MeasurableFunctionUP ExtendedRealOrderLimit
  RealErrorOrderLimit RealScalarOrderLimits RealFiniteOrderLimitSum.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryCutoffFieldMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundarySingleCutoffApproximation.
Variables (R : realType) (m k : nat).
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
Variable U : set E.
Local Notation mu := (measure_restrict Leb U).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation MY f a := (M YT f /\ I (fun x => (NY (f x))^+2) a).
Local Notation MH f a := (M HT f /\ I (fun x => (NH (f x))^+2) a).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variable eta : X -> R^o.
Variable J : X -> Hom X R^o.
Variable L : R.
Hypotheses (hEta : is_norm_class_one_field NX (fun z : R^o => `|z|) setT eta J)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Local Notation C v := (fun x => eta x*:v x).
Local Notation P v x := (hom_comp (scalar_coefficient_linear_map (v x)) (J x)).
Local Notation G v F := (fun x => P v x+eta x*:F x).

Theorem giusti_10_20_cutoff_approximation (u : X -> Y) (F : X -> H)
    (u_j : nat -> X -> Y) (F_j : nat -> X -> H) (a b : nat -> R) :
  (forall j, MY (fun x => u_j j x-u x) (a j)) ->
  (forall j, MH (fun x => F_j j x-F x) (b j)) ->
  Lim a -> Lim b ->
  exists p q : nat -> R,
    (forall j, MY (fun x => C (u_j j) x-C u x) (p j)) /\
    (forall j, MH (fun x => G (u_j j) (F_j j) x-G u F x) (q j)) /\
    Lim p /\ Lim q.
Proof.
move=> hu hF hAL hBL.
have hStep j : exists pq : R*R,
    MY (fun x => C (u_j j) x-C u x) pq.1 /\ 0 <= pq.1 <= a j /\
    MH (fun x => G (u_j j) (F_j j) x-G u F x) pq.2 /\
    0 <= pq.2 <= 2*(b j+L^+2*(a j)).
  pose v x := u_j j x-u x.
  pose D x := F_j j x-F x.
  have [hpM [hqM [p [q [hp [hP [hq hQ]]]]]]] :=
    @giusti_10_1_cutoff_field_square_moment R m k U eta J hEta v D L hL hEtaB hJ
      (a j) (b j) (hu j).1 (hu j).2 (hF j).1 (hF j).2.
  have eU : C v = fun x => C (u_j j) x-C u x.
    by apply: funext=> x; rewrite /v scalerBr.
  have eG : G v D = fun x => G (u_j j) (F_j j) x-G u F x.
    apply: funext=> x; apply: hom_ext=> y.
    have subE (A B : H) (z : X) : (A-B) z = A z-B z.
      have h : (A-B) z+B z = A z by rewrite -hom_addE subrK.
      by rewrite -h addrK.
    rewrite !hom_addE !hom_scaleE !hom_compE !subE.
    change (J x y*:(u_j j x-u x)+eta x*:(F_j j x y-F x y) =
      J x y*:u_j j x+eta x*:F_j j x y-(J x y*:u x+eta x*:F x y)).
    by rewrite !scalerBr opprD addrACA.
  have eF : @giusti_10_1_cutoff_gradient R E H eta D (fun x => P v x) = G v D.
    by apply: funext=> x; rewrite /giusti_10_1_cutoff_gradient addrC.
  have eU2 : (fun x => (NY (C v x))^+2) = (fun x => (NY (C (u_j j) x-C u x))^+2).
    by apply: funext=> x; rewrite /v scalerBr.
  have eG2 : (fun x => (NH ((@giusti_10_1_cutoff_gradient R E H eta D (fun z => P v z)) x))^+2) =
      (fun x => (NH (G (u_j j) (F_j j) x-G u F x))^+2).
    by rewrite eF; apply: funext=> x; rewrite (congr1 (fun F : X -> H => F x) eG).
  rewrite eU in hpM; rewrite eU2 in hp; rewrite eF eG in hqM; rewrite eG2 in hq.
  exists (p,q); exact: (conj (conj hpM hp) (conj hP (conj (conj hqM hq) hQ))).
have [pq h] := choice hStep.
exists (fun j => (pq j).1), (fun j => (pq j).2); split; first by move=> j; exact: (h j).1.
split; first by move=> j; exact: (h j).2.2.1.
split.
- apply: (@real_integral_error_comparison_limit R _ _ 0 _ hAL)=> j.
  have /andP[h0 hB] := (h j).2.1.
  by rewrite subr0 (ger0_norm h0).
apply: (@real_integral_error_comparison_limit R _ (fun j => 2*(b j+L^+2*(a j))) 0).
- move=> j; have /andP[h0 hB] := (h j).2.2.2.
  by rewrite subr0 (ger0_norm h0).
have hScaled := @real_scalar_order_limit R a 0 (L^+2) hAL.
rewrite mulr0 in hScaled.
have hSum := @real_finite_order_limit_sum R _ _ 0 0 hBL hScaled.
rewrite add0r in hSum.
by move: (@real_scalar_order_limit R _ 0 2 hSum); rewrite mulr0.
Qed.
End BoundarySingleCutoffApproximation.

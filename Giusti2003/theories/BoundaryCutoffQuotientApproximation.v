(** Giusti (2003), section 8.4 and Proposition 10.1, pp. 350–351.
    At a fixed tangential step, taking the quotient and applying a
    smooth cutoff gives the actual quadratic-mean limits of the
    corresponding values and gradients of the approximants. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom NormHigherCurveDerivativeUP DifferenceQuotientBasics NormDifferentialUP NormClassOneUP
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP VectorDaniellPairingMeasurability VectorDaniellHypotheses
  ExtendedRealOrderLimit RealScalarOrderLimits RealErrorOrderLimit RealFiniteOrderLimitSum.
From Giusti2003 Require Import BoundaryPrincipalEnergy.
From Giusti2003 Require Import BoundaryMeasurableDifferenceMoment BoundaryCutoffFieldMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCutoffQuotientApproximation.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation mu := (measure_restrict Leb half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation M T f := (is_measure_measurable_function mu (partial_function_total (f : E -> T))).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variables (e : X) (t : R).
Hypothesis hE : normal e = 0.
Hypotheses (hSepY : is_separable_normed_space (inner_norm_real_norm hY))
  (hSepH : is_separable_normed_space (inner_norm_real_norm hH)).
Variables (eta : X -> R^o) (J : X -> Hom X R^o) (L : R).
Hypotheses (hEta : is_norm_class_one_field NX NS setT eta J)
  (hL : 0 <= L) (hEtaB : forall x, `|eta x| <= 1)
  (hJ : forall x y, `|J x y| <= L*NX y).
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation Z f := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q f x)) (J x)).
Local Notation C f := (fun x => eta x*:Q f x).
Local Notation G f F := (@giusti_10_1_cutoff_gradient R E H eta (Q F) (Z f)).
Local Notation Vmoment f p := (M YT f /\ I (SqY f) p).
Local Notation Gmoment f p := (M HT f /\ I (SqH f) p).
Local Notation K := (8*(t^-1)^+2).

Lemma giusti_10_1_cutoff_quotient_moment (u : X -> Y) (F : X -> H) a b :
  Vmoment u a -> Gmoment F b ->
  exists p q, Vmoment (C u) p /\ 0 <= p <= K*a /\
    Gmoment (G u F) q /\ 0 <= q <= 2*(K*b+L^+2*(K*a)).
Proof.
move=> [hu ha] [hF hb].
have [hU [a' [ha' /andP[_ haB]]]] :=
  @giusti_8_1_tangential_measurable_difference_moment R n Y dotY hY hSepY e t hE u a hu ha.
have [hP [b' [hb' /andP[_ hbB]]]] :=
  @giusti_8_1_tangential_measurable_difference_moment R n H dotH hH hSepH e t hE F b hF hb.
have [hC [hG [p [q [hp [/andP[h0 hpa] [hq /andP[hq0 hqb]]]]]]]] :=
  @giusti_10_1_cutoff_field_square_moment R n.+1 k half eta J hEta (Q u) (Q F) L hL hEtaB hJ
    a' b' hU ha' hP hb'.
exists p,q; split; first by split.
split; first by rewrite h0 (le_trans hpa haB).
split; first by split.
rewrite hq0.
apply: le_trans hqb _.
apply: (@ler_wpM2l R 2 (ler0n R 2)).
exact: lerD hbB (@ler_wpM2l R (L^+2) (sqr_ge0 _) _ _ haB).
Qed.

Theorem giusti_10_1_cutoff_quotient_approximation (u : X -> Y) (F : X -> H)
    (u_j : nat -> X -> Y) (F_j : nat -> X -> H) (a b : nat -> R) :
  (forall j, Vmoment (fun x => u_j j x-u x) (a j)) ->
  (forall j, Gmoment (fun x => F_j j x-F x) (b j)) ->
  Lim a -> Lim b ->
  exists p q : nat -> R,
    (forall j, Vmoment (fun x => C (u_j j) x-C u x) (p j)) /\
    (forall j, Gmoment (fun x => G (u_j j) (F_j j) x-G u F x) (q j)) /\
    Lim p /\ Lim q.
Proof.
move=> hu hF hAL hBL.
have eQ (V : lmodType R) (f g : X -> V) x :
    Q (fun y => f y-g y) x = Q f x-Q g x.
  rewrite /difference_quotient_dir -scalerBr !opprB.
  rewrite [(f (x+t*:e)-g (x+t*:e)+(_+_))]addrACA.
  rewrite [(f (x+t*:e)-f x+(_+_))]addrACA.
  by rewrite [(-g (x+t*:e)+ - f x)]addrC.
have step j : exists pq : R*R,
    Vmoment (fun x => C (u_j j) x-C u x) pq.1 /\ 0 <= pq.1 <= K*a j /\
    Gmoment (fun x => G (u_j j) (F_j j) x-G u F x) pq.2 /\
    0 <= pq.2 <= 2*(K*b j+L^+2*(K*a j)).
  pose v x := u_j j x-u x.
  pose P x := F_j j x-F x.
  have [p [q [hp [hpB [hq hqB]]]]] := @giusti_10_1_cutoff_quotient_moment
    v P (a j) (b j) (hu j) (hF j).
  have eU : C v = fun x => C (u_j j) x-C u x.
    by apply: funext=> x; rewrite /v eQ scalerBr.
  have eG : G v P = fun x => G (u_j j) (F_j j) x-G u F x.
    apply: funext=> x.
    apply: hom_ext=> y.
    have subE (A B : H) (z : X) : (A-B) z = A z-B z.
      have h : (A-B) z+B z = A z by rewrite -hom_addE subrK.
      by rewrite -h addrK.
    rewrite /giusti_10_1_cutoff_gradient /v /P (eQ Y (u_j j) u x) (eQ H (F_j j) F x)
      subE !hom_addE !hom_scaleE !hom_compE !subE.
    change (eta x*:(Q (F_j j) x y-Q F x y)+J x y*:(Q (u_j j) x-Q u x) =
      eta x*:Q (F_j j) x y+J x y*:Q (u_j j) x-(eta x*:Q F x y+J x y*:Q u x)).
    by rewrite !scalerBr opprD addrACA.
  have eU2 : SqY (C v) = SqY (fun x => C (u_j j) x-C u x).
    by apply: funext=> x; rewrite /v eQ scalerBr.
  have eG2 : SqH (G v P) = SqH (fun x => G (u_j j) (F_j j) x-G u F x).
    by apply: funext=> x; rewrite (congr1 (fun F : X -> H => F x) eG).
  have [hpM hpI] := hp.
  have [hqM hqI] := hq.
  rewrite eU in hpM; rewrite eU2 in hpI; rewrite eG in hqM; rewrite eG2 in hqI.
  exists (p,q); cbn [fst snd].
  exact (conj (conj hpM hpI) (conj hpB (conj (conj hqM hqI) hqB))).
have [pq h] := choice step.
exists (fun j => (pq j).1), (fun j => (pq j).2); split; first by move=> j; exact: (h j).1.
split; first by move=> j; exact: (h j).2.2.1.
have hKA : Lim (fun j => K*a j).
  by move: (@real_scalar_order_limit R a 0 K hAL); rewrite mulr0.
have hKB : Lim (fun j => K*b j).
  by move: (@real_scalar_order_limit R b 0 K hBL); rewrite mulr0.
split.
- apply: (@real_integral_error_comparison_limit R _ _ 0 _ hKA)=> j.
  have /andP[h0 hB] := (h j).2.1.
  by rewrite subr0 (ger0_norm h0).
apply: (@real_integral_error_comparison_limit R _ (fun j => 2*(K*b j+L^+2*(K*a j))) 0).
- move=> j; have /andP[h0 hB] := (h j).2.2.2.
  by rewrite subr0 (ger0_norm h0).
have hLA : Lim (fun j => L^+2*(K*a j)).
  by move: (real_scalar_order_limit (L^+2) hKA); rewrite mulr0.
have hSum := @real_finite_order_limit_sum R _ _ 0 0 hKB hLA.
rewrite add0r in hSum.
by move: (real_scalar_order_limit 2 hSum); rewrite mulr0.
Qed.
End BoundaryCutoffQuotientApproximation.

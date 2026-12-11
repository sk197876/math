(** Federer (1969), 5.2.3, p. 534, referring to 5.1.10:
    in the squeezed tests, the terms of order one
    and two tend to zero. The rank-one diagonal term remains. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals constructive_ereal
  lra ring.
From Federer Require Import Bilinear InnerProductUP InnerNorm
  MeasureUP MeasureIntegralUP MeasureIntegralBounds MeasureIntegralUniqueness RealTotalCharacteristicBounds
  SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [elliptic_thin_polynomial_limit]: the thin-limit
    comparison in Federer 5.2.3, p. 534, referring to the
    nonparametric Legendre argument in 5.1.10. *)
Local Lemma elliptic_thin_polynomial_limit (R : realType) (p q r : R) :
  (forall t : R, 0 < t -> 0 <= p + t * q + t ^+ 2 * r) -> 0 <= p.
Proof.
move=> hP; rewrite leNgt; apply/negP=> hp.
pose C := `|q| + `|r| + 1.
have hq := normr_ge0 q.
have hr := normr_ge0 r.
have hC : 0 < C by rewrite /C; lra.
pose t := Order.min 1 (-p) / C / 2.
have hMin : 0 < Order.min 1 (-p) by rewrite lt_min ltr01 oppr_gt0.
have ht : 0 < t by rewrite /t !divr_gt0 // ltr0n.
have ht1 : t <= 1.
  have hSm : Order.min 1 (-p) <= 1 by rewrite ge_min lexx.
  have hC1 : 1 <= C by rewrite /C; lra.
  rewrite /t !ler_pdivrMr ?ltr0n //.
  nra.
have htP : t * C <= - p / 2.
  have hSm : Order.min 1 (-p) <= -p by rewrite ge_min lexx orbT.
  have hEq : t * C = Order.min 1 (-p) / 2.
    transitivity ((Order.min 1 (-p) / C * C) / 2); first by rewrite /t; ring.
    by rewrite divfK // gt_eqF.
  rewrite hEq; apply: ler_wpM2r hSm.
  by rewrite invr_ge0 ler0n.
have hB1 := ler_wpM2l (ltW ht) (ler_norm q).
have hB2 := ler_wpM2l (sqr_ge0 t) (ler_norm r).
have hT : t ^+ 2 <= t.
  have h := ler_wpM2l (ltW ht) ht1.
  by rewrite mulr1 in h.
have hB3 : t ^+ 2 * `|r| <= t * `|r| := ler_wpM2r (normr_ge0 r) hT.
have hC' := hP t ht.
rewrite /C in htP.
nra.
Qed.

Section ThinTestLimit.
Variable R : realType.
Variable X : choiceType.
Variable V : lmodType R.
Variable S : V -> V -> R.
Hypothesis hS : is_symmetric_bilinear S.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable z : V.
Variable h : X -> R.
Variable w : X -> V.
Local Notation I := (fun (f : X -> R) (q : R) =>
  is_measure_integral mu (real_total_integrand f) q%:E).
Local Notation D := (fun (t : R) x => h x *: z + t *: w x).

(** Source for [elliptic_rank_one_limit_from_squeezed_energy]:
    the implication in Federer 5.2.3, p. 534, after applying
    the original energy inequality to the thin tests. Apply it
    with S equal to A minus c times the Hom inner product. *)
Theorem elliptic_rank_one_limit_from_squeezed_energy (a b c : R) :
  0 < a -> I (fun x => h x ^+ 2) a ->
  I (fun x => h x * S z (w x)) b -> I (fun x => S (w x) (w x)) c ->
  (forall t : R, 0 < t -> exists s, I (fun x => S (D t x) (D t x)) s /\ 0 <= s) ->
  0 <= S z z.
Proof.
move=> ha hNorm hCross hSmall hThin.
have hPolynomial t : 0 < t -> 0 <= a * S z z + t * (2 * b) + t ^+ 2 * c.
  move=> ht.
  have [s [hs hS0]] := hThin t ht.
  have hFirst := real_total_integral_scale hm (S z z) hNorm.
  have hSecond := real_total_integral_scale hm (2 * t) hCross.
  have hThird := real_total_integral_scale hm (t ^+ 2) hSmall.
  have hSum := real_total_integral_add hm (real_total_integral_add hm hFirst hSecond) hThird.
  have hEq : (fun x => S (D t x) (D t x)) =
      (fun x => (S z z * h x ^+ 2 + (2 * t) * (h x * S z (w x))) + t ^+ 2 * S (w x) (w x)).
    apply: funext=> x.
    rewrite (bilDl hS.1) !(bilDr hS.1) !(bilZl hS.1) !(bilZr hS.1)
      (hS.2 (w x) z).
    change (h x * (h x * S z z) + h x * (t * S z (w x)) +
      (t * (h x * S z (w x)) + t * (t * S (w x) (w x))) =
      (S z z * h x ^+ 2 + (2 * t) * (h x * S z (w x))) + t ^+ 2 * S (w x) (w x)).
    ring.
  rewrite hEq in hs.
  have hSame := EFin_inj (measure_integral_unique hs hSum).
  nra.
have h0 := @elliptic_thin_polynomial_limit R (a * S z z) (2 * b) c hPolynomial.
by move: h0; rewrite pmulr_rge0.
Qed.
End ThinTestLimit.

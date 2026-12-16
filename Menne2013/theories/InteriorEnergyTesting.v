(** Menne (2013), first reduction in Theorem 3.4, p. 723.
    The tested equality passes to the quadratic limit of
    compact test gradients, so the equation can be tested
    against the zero-trace correction's own gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import InnerProductUP InnerNorm InnerMetric RealNormUP LinearBasis Bilinear
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP PartialFunctionBasic
  SummableRealFunctionUP SummableRealArithmetic RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryVolumeLoad.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorEnergyTesting.
Variables (R : realType) (X : choiceType) (H : lmodType R).
Variable dot : H -> H -> R.
Hypothesis hH : is_inner_product dot.
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hH).
Variables (n : nat) (e : 'I_n -> H).
Hypothesis hBase : is_basis e.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation M F := (is_measure_measurable_function mu (partial_function_total (F : X -> T))).
Local Notation I F b := (is_measure_integral mu (real_total_integrand F) b%:E).
Local Notation Sq F := (fun x : X => (NH (F x))^+2).
Local Notation Pair F G := (fun x : X => dot (F x) (G x)).

Theorem menne_3_4_test_at_quadratic_gradient_limit (U V F : X -> H) a b c :
  M U -> M V -> M F -> I (Sq U) a -> I (Sq V) b -> I (Sq F) c ->
  (forall eps : R, 0 < eps -> exists (P : X -> H) s d,
    M (fun x => F x-P x) /\ I (Sq (fun x => F x-P x)) s /\ s < eps^+2 /\
    I (Pair U P) d /\ I (Pair V P) d) ->
  exists w, I (Pair U F) w /\ I (Pair V F) w.
Proof.
move=> hu hv hf ha hb hc hTests.
have hPair A B u v : M A -> M B -> I (Sq A) u -> I (Sq B) v ->
    exists l, I (Pair A B) l /\ `|l| <= Num.sqrt u*Num.sqrt v.
  move=> hA hB ha0 hb0.
  exact: (@giusti_10_1_volume_load_of_square_bound R X H dot hH n e hBase
    mu hm A B u v v hA hB ha0 hb0 (lexx _)).
have [u [hU _]] := @hPair U F a c hu hf ha hc.
have [v [hV _]] := @hPair V F b c hv hf hb hc.
have hTol eps : 0 < eps -> `|u-v| <= (Num.sqrt a+Num.sqrt b)*eps.
  move=> he.
  have [P [s [d [hP [hs [hsE [hUP hVP]]]]]]] := hTests eps he.
  pose E x := F x-P x.
  have [uE [hUE hUb]] := @hPair U E a s hu hP ha hs.
  have [vE [hVE hVb]] := @hPair V E b s hv hP hb hs.
  have sub_pair A : (fun x => Pair A F x-Pair A P x)=Pair A E.
    by apply: funext=> x; rewrite /E (bilBr (inner_bilinear hH)).
  have huDiff := @real_total_integral_subtract R X mu hm _ _ _ _ hU hUP.
  have hvDiff := @real_total_integral_subtract R X mu hm _ _ _ _ hV hVP.
  rewrite !sub_pair in huDiff hvDiff.
  have eU := EFin_inj (measure_integral_unique huDiff hUE).
  have eV := EFin_inj (measure_integral_unique hvDiff hVE).
  have eDiff : u-v=(u-d)-(v-d) by ring.
  rewrite eDiff eU eV.
  have hs0 : 0 <= s.
    have hi := @total_integral_nonnegative R X mu _ _ hm (fun x => sqr_ge0 (NH (E x))) hs.
    by move: hi; rewrite lee_fin.
  have hsB : Num.sqrt s <= eps by rewrite -(ler_sqr (sqrtr_ge0 s) (ltW he)) (sqr_sqrtr hs0); exact: ltW hsE.
  apply: le_trans (ler_normB uE vE) _.
  rewrite mulrDl.
  exact: lerD (le_trans hUb (ler_wpM2l (sqrtr_ge0 _) hsB))
    (le_trans hVb (ler_wpM2l (sqrtr_ge0 _) hsB)).
have eUV : u=v.
  apply/eqP; rewrite -subr_eq0 -normr_eq0 eq_le normr_ge0 andbT.
  apply/ler_addgt0Pr=> d hd.
  pose C := Num.sqrt a+Num.sqrt b.
  have hC : 0 <= C := addr_ge0 (sqrtr_ge0 _) (sqrtr_ge0 _).
  have hOne : (1:R) <= C+1 by rewrite -{1}(add0r (1:R)) lerD2r.
  have hDen : 0 < C+1 := lt_le_trans (ltr01 : (0:R) < 1) hOne.
  pose eps := d/(C+1).
  have he : 0 < eps := divr_gt0 hd hDen.
  rewrite add0r; apply: le_trans (hTol eps he) _; apply: ltW.
  have eqd : (C+1)*eps=d by rewrite /eps mulrCA mulfV ?gt_eqF // mulr1.
  by rewrite -eqd (ltr_pM2r he) ltrDl.
exists u; split; first exact hU.
by rewrite eUV.
Qed.
End InteriorEnergyTesting.

(** Federer (1969), 4.2.6, pp. 402 and 404: sigma_m = sigma_m o sigma_(m+1)
    for m < n ("Similarly we verify ... sigma_m = sigma_m o sigma_(m+1)",
    p. 404).  The proof computes u_m(sigma_(m+1)(x)) = u_m(x)/u_(m+1)(x)
    with the even lattice point nearest to x, and then compares the
    truncations coordinatewise. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals lra ring.
From Federer Require Import GrassmannAbbreviations CubicalSkeletonParity
  CubicalSkeleton CubicalRetractionOrder CubicalRetraction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section CubicalClampComposition.
Variable R : realType.
Implicit Types (s u v : R).

Lemma cubical_clamp_norm s v : 0 < v ->
  `|cubical_clamp (s / v)| = Num.min 1 (`|s| / v).
Proof.
move=> hv; have hv' : 0 < v^-1 by rewrite invr_gt0.
have hn : `|s / v| = `|s| / v by rewrite normrM normfV (gtr0_norm hv).
case: (cubical_clamp_cases (s / v))=> [[h ->]|[h ->]|[h ->]].
- rewrite hn; apply/esym/min_idPr; rewrite -hn ler_norml; exact: h.
- rewrite normr1; apply/esym/min_idPl.
  by have := ler_norm (s / v); rewrite hn; lra.
- rewrite normrN normr1; apply/esym/min_idPl.
  by have := ler_norm (- (s / v)); rewrite normrN hn; lra.
Qed.

Lemma cubical_clamp_compose s u v : 0 < u -> u <= v ->
  cubical_clamp (cubical_clamp (s / v) / (u / v)) = cubical_clamp (s / u).
Proof.
move=> hu huv; have hv : 0 < v by exact: lt_le_trans hu huv.
have hvu : 1 <= v / u by rewrite ler_pdivlMr // mul1r.
case: (cubical_clamp_cases (s / v))=> [[h ->]|[h ->]|[h ->]].
- by congr cubical_clamp; field; rewrite ?gt_eqF.
- rewrite invf_div mul1r cubical_clamp_ge1 // cubical_clamp_ge1 //.
  rewrite ler_pdivlMr // mul1r; rewrite ler_pdivlMr // mul1r in h.
  exact: le_trans huv h.
- rewrite invf_div mulN1r cubical_clamp_le1 ?lerN2 //.
  rewrite cubical_clamp_le1 //.
  rewrite ler_pdivrMr // mulN1r; rewrite ler_pdivrMr // mulN1r in h.
  by apply: le_trans h _; rewrite lerN2.
Qed.

End CubicalClampComposition.

Section CubicalRetractionComposition.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation u := (@cubical_retraction_weight R n).
Local Notation sigma := (@cubical_retraction R n).
Implicit Types (x y z : X) (m : nat).

Let centre x : X := [ffun i => cubical_even_round (x i)].

Let centre_even x : cubical_even_point (centre x).
Proof. by move=> i; rewrite ffunE cubical_even_round_even. Qed.

Let centre_close x i : `|x i - centre x i| <= 1.
Proof.
rewrite ffunE; have [h1 h2] := cubical_even_round_bounds (x i).
by rewrite ler_norml; apply/andP; split; lra.
Qed.

(** Supporting: u_m(sigma_(m+1)(x)) = u_m(x)/u_(m+1)(x), the key step
    of "Similarly we verify", Federer 4.2.6, p. 404. *)
Lemma cubical_retraction_weight_compose m x :
  (m < n)%N -> 0 < u m x ->
  u m (sigma m.+1 x) = u m x / u m.+1 x.
Proof.
move=> hm hu.
have hv : 0 < u m.+1 x := lt_le_trans hu (federer_4_2_6_weight_succ x hm).
have huv := federer_4_2_6_weight_succ x hm.
have hclose i : `|sigma m.+1 x i - centre x i| <= 1.
  rewrite /cubical_retraction !ffunE addrC addKr.
  exact: cubical_clamp_bound.
rewrite (federer_4_2_6_weight_lattice hm (centre_even x) hclose).
have -> : (fun i => `|sigma m.+1 x i - centre x i|) =
    (fun i => Num.min 1 (cubical_even_distance (x i) / u m.+1 x)).
  apply: funext=> i; rewrite /cubical_retraction !ffunE addrC addKr.
  exact: cubical_clamp_norm.
have hg : {homo (fun t => Num.min 1 (t / u m.+1 x)) : s t / s <= t}.
  move=> s t hst; rewrite le_min ge_min lexx /= ge_min.
  by rewrite ler_pM2r ?invr_gt0 // hst orbT.
rewrite (cubical_order_statistic_monotone
  (fun i => cubical_even_distance (x i)) hm hg).
have -> : cubical_order_statistic (fun i => cubical_even_distance (x i)) m =
    u m x by rewrite /cubical_retraction_weight hm.
by apply/min_idPr; rewrite ler_pdivrMr // mul1r.
Qed.

(** Source for [federer_4_2_6_retraction_compose]: sigma_m =
    sigma_m o sigma_(m+1) for m < n on R^n ~ W''_(n-m-1), Federer
    4.2.6, pp. 402 and 404; sigma_(m+1)(x) lies in the domain of
    sigma_m whenever x does. *)
Theorem federer_4_2_6_retraction_compose m x :
  (m < n)%N -> 0 < u m x ->
  0 < u m (sigma m.+1 x) /\ sigma m (sigma m.+1 x) = sigma m x.
Proof.
move=> hm hu.
have huv := federer_4_2_6_weight_succ x hm.
have hv : 0 < u m.+1 x := lt_le_trans hu huv.
have hw := cubical_retraction_weight_compose hm hu.
have hpos : 0 < u m (sigma m.+1 x) by rewrite hw divr_gt0.
split=> //; apply/ffunP=> i.
have hclose j : `|sigma m.+1 x j - centre x j| <= 1.
  rewrite /cubical_retraction !ffunE addrC addKr.
  exact: cubical_clamp_bound.
rewrite (federer_4_2_6_retraction_lattice (centre_even x) hclose hpos).
have -> : sigma m.+1 x i - centre x i =
    cubical_clamp ((x i - centre x i) / u m.+1 x).
  by rewrite /cubical_retraction !ffunE addrC addKr.
rewrite hw cubical_clamp_compose //.
by rewrite /cubical_retraction !ffunE.
Qed.

End CubicalRetractionComposition.

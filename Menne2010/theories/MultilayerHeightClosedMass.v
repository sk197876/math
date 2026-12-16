(** Menne (2010), proof of Lemma 3.12(1), p. 387. Preserve the
    closed-ball excess under the change of scale and the relocation
    of the unit-ball components. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets functions reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic RadonMeasureUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifoldSimilarity AllardVarifoldBlowup.
From Menne2010 Require Import MultilayerMovingClosedBalls.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MultilayerHeightClosedMass.
Variables (R : realType) (X : metricType R).
Local Notation B x r := (@metric_open_ball R X x r).
Local Notation K x r := (@metric_closed_ball R X x r).
Local Notation U F r := (\bigcup_(x in [set` F]) B x r).
Local Notation C F r := (\bigcup_(x in [set` F]) K x r).
Hypothesis compact_ball : forall x r, 0 <= r -> compact (K x r).

Lemma menne_3_12_closed_mass_from_open (F G : {fset X}) (mu nu : set X -> \bar R) (r : R) :
  F != fset0 -> 0 <= r < 1 -> is_measure mu -> is_radon_measure mu -> is_measure nu ->
  (forall p, p <= 1 -> nu (U G p) = mu (U F p)) -> (nu (C G r) <= mu (C F r))%E.
Proof.
move=> nonempty /andP[r0 r1] measure_mu radon_mu measure_nu agrees.
rewrite leNgt; apply/negP=> smaller.
have [d [d0 enlarged]] := @menne_3_12_closed_union_right_approximation R X F mu
  compact_ball measure_mu radon_mu r (nu (C G r)) nonempty r0 smaller.
pose p := Num.min (r+d) 1.
have p1 : p <= 1 by rewrite /p ge_min lexx orbT.
have p_d : p <= r+d by rewrite /p ge_min lexx.
have r_p : r < p by rewrite /p lt_min ltrDl d0 r1.
have inside_left : C G r `<=` U G p.
  by move=> y [x Gx close]; exists x=> //; exact: le_lt_trans close r_p.
have inside_right : U F p `<=` C F (r+d).
  by move=> y [x Fx close]; exists x=> //; exact: le_trans (ltW close) p_d.
have order := measure_mono measure_nu inside_left.
rewrite (agrees p p1) in order.
by move: (le_lt_trans (le_trans order (measure_mono measure_mu inside_right)) enlarged); rewrite ltxx.
Qed.

Theorem menne_3_12_relocated_closed_mass (F G : {fset X}) (mu nu : set X -> \bar R) (r : R) :
  F != fset0 -> G != fset0 -> 0 <= r < 1 ->
  is_measure mu -> is_radon_measure mu -> is_measure nu -> is_radon_measure nu ->
  (forall p, p <= 1 -> nu (U G p) = mu (U F p)) -> nu (C G r) = mu (C F r).
Proof.
move=> nonempty_F nonempty_G range measure_mu radon_mu measure_nu radon_nu agrees.
apply/eqP; rewrite eq_le; apply/andP; split.
- exact: (menne_3_12_closed_mass_from_open nonempty_F range measure_mu radon_mu measure_nu agrees).
- exact: (menne_3_12_closed_mass_from_open nonempty_G range measure_nu radon_nu measure_mu (fun p p1 => esym (agrees p p1))).
Qed.

End MultilayerHeightClosedMass.

Section MultilayerHeightClosedSimilarity.
Variables (R : realType) (n k : nat) (c : R).
Local Notation X := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation GB := (grassmann_bundle R n k).
Local Notation h := (@allard_similarity R n c 0).
Local Notation K x r := (@metric_closed_ball R X x r).
Local Notation C F r := (\bigcup_(x in [set` F]) K x r).

Theorem menne_3_12_scaled_closed_mass (F : {fset X}) (V : set GB -> \bar R) (r : R) :
  0 < c -> is_varifold V ->
  let F' : {fset X} := [fset h x | x in F]%fset in
  let V' := @varifold_blowup R n k V 0 c in
  varifold_weight V' (C F' (c*r)) = ((c^+k)%:E * varifold_weight V (C F r))%E.
Proof.
move=> c0 is_V F' V'.
have preimage : h @^-1` C F' (c*r) = C F r.
  apply/seteqP; split=> y.
  - move=> [x /imfsetP[z Fz ->] close]; exists z=> //.
    by move: close; rewrite /metric_closed_ball /mkset /= (@allard_similarity_distance R n c 0 c0 z y) ler_pM2l.
  - move=> [z Fz close]; exists (h z); first by apply/imfsetP; exists z.
    by rewrite /metric_closed_ball /mkset /= (@allard_similarity_distance R n c 0 c0 z y) ler_pM2l.
have weight A : varifold_weight V' A = ((c^+k)%:E * varifold_weight V (h @^-1` A))%E.
  by rewrite /V' !varifold_weightE (@allard_blowup_similarity R n k c 0 c0 V is_V).
by rewrite weight preimage.
Qed.

End MultilayerHeightClosedSimilarity.

(** Federer (1969), 4.3.18, pp. 458–459. The real blowup
    maps are written in ordered product coordinates. The
    change of variables fixes h(t,x)=tx and acts oppositely
    on the scale coordinate and the spatial coordinate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals.
From Federer Require Import EuclideanInnerProduct GrassmannAbbreviations
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticCurrentBlowupMaps.
Variable R : realType.
Variable n : nat.
Local Notation Y := (R_n R n).
Local Notation X := (R_n R (1+n)).
Local Notation bjoin := (@euclidean_block_join R 1 n).
Local Notation bsplit := (@euclidean_block_split R 1 n).
Local Notation e := (@euclidean_one_embed R).
Local Notation pr := (@euclidean_one_project R).

(** Source for [analytic_blowup_pair]: the coordinates in
    Federer 4.3.18, p. 458, with the time factor first. *)
Definition analytic_blowup_pair (t : R) (x : Y) : X := bjoin (e t,x).
Local Notation J := analytic_blowup_pair.

(** Source for [analytic_blowup_time]: p(t,x)=t in
    Federer 4.3.18, p. 458. *)
Definition analytic_blowup_time (w : X) : R := pr (bsplit w).1.

(** Source for [analytic_blowup_space]: q(t,x)=x in
    Federer 4.3.18, p. 458. *)
Definition analytic_blowup_space (w : X) : Y := (bsplit w).2.

Local Notation p := analytic_blowup_time.
Local Notation q := analytic_blowup_space.

(** Source for [analytic_blowup_product]: the analytic
    multiplication h(t,x)=tx, Federer 4.3.18, p. 458. *)
Definition analytic_blowup_product (w : X) : Y := p w *: q w.

(** Source for [analytic_blowup_inverse_scaling]: the
    change k(t,x)=(t,t^{-1}x) on positive times in
    Federer 4.3.18, p. 458. *)
Definition analytic_blowup_inverse_scaling (w : X) : X := J (p w) ((p w)^-1 *: q w).

(** Source for [analytic_blowup_action]: the linear
    automorphism alpha(t,x)=(r^{-1}t,rx) in
    Federer 4.3.18, p. 459, for r>0. *)
Definition analytic_blowup_action (r : R) (w : X) : X := J (r^-1 * p w) (r*:q w).

Local Notation h := analytic_blowup_product.
Local Notation k := analytic_blowup_inverse_scaling.
Local Notation a := analytic_blowup_action.

(** Source for [analytic_blowup_pair_time]: the time projection
    in the construction of 4.3.18, p. 458. *)
Lemma analytic_blowup_pair_time t x : p (J t x) = t.
Proof. by rewrite /p /J euclidean_block_joinK euclidean_one_embedK. Qed.

(** Source for [analytic_blowup_pair_space]: the space projection
    in the construction of 4.3.18, p. 458. *)
Lemma analytic_blowup_pair_space t x : q (J t x) = x.
Proof. by rewrite /q /J euclidean_block_joinK. Qed.

(** Source for [analytic_blowup_pair_eta]: the ordered coordinates
    of 4.3.18, p. 458, cover the whole cylinder. *)
Lemma analytic_blowup_pair_eta w : J (p w) (q w) = w.
Proof. by rewrite /J /p /q euclidean_one_projectK euclidean_block_splitK. Qed.

(** Source for [analytic_blowup_product_inverse_scaling]:
    h(k(t,x))=x on the positive time domain of Federer
    4.3.18, p. 458. *)
Lemma analytic_blowup_product_inverse_scaling w :
  0 < p w -> h (k w) = q w.
Proof.
move=> ht.
rewrite /h /k analytic_blowup_pair_time analytic_blowup_pair_space scalerA.
by rewrite mulfV ?scale1r ?gt_eqF.
Qed.

(** Source for [analytic_blowup_inverse_scaling_product]:
    k(t,tx)=(t,x) for positive t in Federer 4.3.18, p. 458. *)
Lemma analytic_blowup_inverse_scaling_product t x :
  0 < t -> k (J t (t*:x)) = J t x.
Proof.
move=> ht.
by rewrite /k analytic_blowup_pair_time analytic_blowup_pair_space
  scalerA mulVf ?scale1r ?gt_eqF.
Qed.

(** Source for [analytic_blowup_action_product]: h composed
    with alpha equals h, Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_action_product r w : 0 < r -> h (a r w)=h w.
Proof.
move=> hr; rewrite /h /a analytic_blowup_pair_time analytic_blowup_pair_space scalerA.
by rewrite mulrAC mulVf ?mul1r ?gt_eqF.
Qed.

(** Source for [analytic_blowup_action_inverse_scaling]:
    alpha composed with k equals k composed with
    (t,x) mapped to (r^{-1}t,x), Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_action_inverse_scaling r w :
  0 < r -> a r (k w) = k (J (r^-1 * p w) (q w)).
Proof.
move=> hr.
rewrite /a /k !analytic_blowup_pair_time !analytic_blowup_pair_space scalerA.
by rewrite invfM invrK.
Qed.

(** Source for [analytic_blowup_action_zero_time]: alpha
    preserves the zero-time plane in Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_action_zero_time r w :
  0 < r -> (p (a r w)=0 <-> p w=0).
Proof.
move=> hr; rewrite /a analytic_blowup_pair_time.
split; last by move=> ->; rewrite mulr0.
move=> h0; have he := congr1 (fun s : R => r*s) h0.
by rewrite mulr0 mulrA mulfV ?mul1r ?gt_eqF in he.
Qed.
End AnalyticCurrentBlowupMaps.

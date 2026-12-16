(** MK2, Remark 4.9. The scalar ramp for the smooth cylindrical
    cutoff, before regularisation. *)
From mathcomp Require Import all_boot all_order all_algebra reals lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HeightCutoffRamp.
Variable R : realType.

Definition mk2_unit_clip (t : R) : R := Num.max 0 (Num.min 1 t).

Lemma mk2_unit_clip_range t : 0<=mk2_unit_clip t<=1.
Proof.
rewrite /mk2_unit_clip le_max lexx ge_max ge_min lexx ler01.
by [].
Qed.

Lemma mk2_unit_clip_one t : 1<=t -> mk2_unit_clip t = 1.
Proof. by move=> ht; rewrite /mk2_unit_clip minEle ht maxEle ler01. Qed.

Lemma mk2_unit_clip_zero t : t<=0 -> mk2_unit_clip t = 0.
Proof.
move=> ht; rewrite /mk2_unit_clip.
have hT : t<=1 := le_trans ht ler01.
by rewrite minEge hT maxEge ht.
Qed.

Lemma mk2_unit_clip_lipschitz s t : `|mk2_unit_clip s-mk2_unit_clip t|<=`|s-t|.
Proof.
have h d e : mk2_unit_clip d-mk2_unit_clip e<=`|d-e|.
  pose k := `|d-e|.
  have hk : 0<=k := normr_ge0 _.
  have he : d<=k+e by rewrite -lerBlDr; exact: ler_norm.
  rewrite lerBlDr /mk2_unit_clip addr_maxr.
  apply: le_max2; first by rewrite addr0.
  rewrite addr_minr.
  have hk1 : 1<=k+1 by rewrite [k+1]addrC lerDl.
  exact: (le_min2 hk1 he).
rewrite ler_norml; apply/andP; split; last exact: h.
by rewrite -lerN2 opprB opprK -[s-t]opprB normrN; exact: h.
Qed.
End HeightCutoffRamp.

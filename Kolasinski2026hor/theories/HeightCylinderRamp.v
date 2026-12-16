(** MK2, Remark 4.9. Put a Lipschitz ramp between two
    concentric cylinders, leaving margins for smoothing. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerNormDifferential InnerMetric HilbertFormCompactness
  RealNormUP NormClassOneUP NormOpenDomainLaws.
From Allard Require Import AllardGrassmann.
From MK2 Require Import HeightCylinderGeometry HeightCutoffRamp.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightCylinderRamp.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation X := (R_n R n).
Local Notation E := (inner_metric_space hP).
Local Notation G := (projection_grassmann R n m).
Local Notation ident := (hom_of_linear (linear_id X)).
Local Notation pc q := (ident-set_val q).
Local Notation C := (@mk2_closed_cylinder R n m).

Definition mk2_cylinder_gauge (q : G) (a x : E) : R :=
  Num.max (N (set_val q (x-a))) (N (pc q (x-a))).

Lemma mk2_cylinder_gauge_le (q : G) (a x : E) (s : R) :
  C q a s s x <-> mk2_cylinder_gauge q a x<=s.
Proof. by rewrite /mk2_cylinder_gauge ge_max; split=> [/= [? ?]|/andP[? ?]]; [apply/andP|]. Qed.

Lemma mk2_cylinder_gauge_lipschitz (q : G) (a x y : E) :
  `|mk2_cylinder_gauge q a x-mk2_cylinder_gauge q a y|<=N (x-y).
Proof.
have hDiff (u v : E) : (u-a)-(v-a)=u-v by rewrite opprB addrA subrK.
have hOne (u v : E) : mk2_cylinder_gauge q a u-mk2_cylinder_gauge q a v<=N (u-v).
  have [hp hq] := mk2_cylinder_projection_nonexpansion q (u-v).
  rewrite /mk2_cylinder_gauge lerBlDr addr_maxr.
  apply: le_max2.
  - rewrite -lerBlDr.
    apply: le_trans (ler_norm _) _.
    apply: le_trans (inner_norm_reverse_triangle hP _ _) _.
    by rewrite -(linB (hom_linear (set_val q))) hDiff.
  - rewrite -lerBlDr.
    apply: le_trans (ler_norm _) _.
    apply: le_trans (inner_norm_reverse_triangle hP _ _) _.
    by rewrite -(linB (hom_linear (pc q))) hDiff.
rewrite ler_norml; apply/andP; split; last exact: hOne.
by rewrite -lerN2 opprB opprK -[x-y]opprB inner_normN; exact: hOne.
Qed.

Definition mk2_cylinder_ramp (q : G) (a : E) (c w : R) (x : E) : R^o :=
  mk2_unit_clip ((c-mk2_cylinder_gauge q a x)/w).

Lemma mk2_cylinder_ramp_range (q : G) (a x : E) (c w : R) :
  0<=mk2_cylinder_ramp q a c w x<=1.
Proof. exact: mk2_unit_clip_range. Qed.

Lemma mk2_cylinder_ramp_lipschitz (q : G) (a : E) (c w : R) :
  0<w -> forall x y,
    `|mk2_cylinder_ramp q a c w x-mk2_cylinder_ramp q a c w y|<=w^-1*N (x-y).
Proof.
move=> hw x y.
apply: le_trans (mk2_unit_clip_lipschitz _ _) _.
have hE : (c-mk2_cylinder_gauge q a x)/w-(c-mk2_cylinder_gauge q a y)/w =
    (mk2_cylinder_gauge q a y-mk2_cylinder_gauge q a x)*w^-1 by ring.
have hWi : 0<=w^-1 by rewrite invr_ge0; exact: ltW.
rewrite hE normrM (ger0_norm hWi) mulrC.
apply: ler_wpM2l; first by rewrite invr_ge0; exact: ltW.
by rewrite -[mk2_cylinder_gauge q a y-mk2_cylinder_gauge q a x]opprB normrN;
  exact: mk2_cylinder_gauge_lipschitz.
Qed.

Lemma mk2_cylinder_ramp_continuous (q : G) (a : E) (c w : R) :
  0<w -> norm_class_zero N (fun t:R^o=>`|t|) setT (mk2_cylinder_ramp q a c w).
Proof.
move=> hw x _; split; first exact: norm_full_domain_interior.
move=> e he; exists (w*e); split; first by rewrite mulr_gt0.
move=> v _ hv.
have h := @mk2_cylinder_ramp_lipschitz q a c w hw (x+v) x.
have heq : x+v-x=v by rewrite [x+v]addrC addrK.
rewrite heq in h.
apply: le_lt_trans h _.
rewrite [w^-1*N v]mulrC.
by rewrite ltr_pdivrMr // [e*w]mulrC.
Qed.

Lemma mk2_cylinder_ramp_plateau (q : G) (a x : E) (c w : R) :
  0<w -> mk2_cylinder_gauge q a x<=c-w -> mk2_cylinder_ramp q a c w x = 1.
Proof.
move=> hw hG; apply: mk2_unit_clip_one.
by rewrite ler_pdivlMr // mul1r lerBrDr addrC -lerBrDr.
Qed.

Lemma mk2_cylinder_ramp_zero (q : G) (a x : E) (c w : R) :
  0<w -> c<=mk2_cylinder_gauge q a x -> mk2_cylinder_ramp q a c w x = 0.
Proof.
move=> hw hG; apply: mk2_unit_clip_zero.
by rewrite ler_pdivrMr // mul0r subr_le0.
Qed.
End HeightCylinderRamp.

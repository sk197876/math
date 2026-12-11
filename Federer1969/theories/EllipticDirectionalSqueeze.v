(** Federer (1969), 5.2.3, p. 534, referring to 5.1.10:
    squeeze a compact test in the direction of the covector.
    The normalized derivative retains the rank-one part and
    multiplies the transverse part by the squeezing radius. *)
From mathcomp Require Import all_boot all_order all_algebra reals ring.
From Federer Require Import Hom TensorUP Bilinear GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRankOneInner InnerProductUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section DirectionalSqueeze.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Variable e : X.
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation P := (euclidean_rank_one_hom e e).
Hypothesis hUnit : B e e = 1.

(** Source for [elliptic_directional_scale]: the directional
    compression of the thin test in Federer 5.1.10,
    used to obtain the Legendre inequality in 5.2.3, p. 534. *)
Definition elliptic_directional_scale (a : R) : Hom X X :=
  hom_of_linear (linear_id X) + (a - 1) *: P.

(** Source for [elliptic_directional_scaleE]: the formula
    for retaining the perpendicular component and scaling
    the parallel component in the thin test referred to
    in Federer 5.2.3, p. 534. *)
Lemma elliptic_directional_scaleE a x :
  elliptic_directional_scale a x = x + ((a - 1) * B x e) *: e.
Proof.
rewrite /elliptic_directional_scale hom_addE hom_of_linearE hom_scaleE.
change (x + (a - 1) *: (B x e *: e) = x + ((a - 1) * B x e) *: e).
by rewrite scalerA.
Qed.

(** Source for [elliptic_directional_scale_comp]: the
    coordinate changes for the thin test of Federer 5.2.3,
    p. 534, compose by multiplying the scale in that direction. *)
Lemma elliptic_directional_scale_comp (a b : R) x :
  elliptic_directional_scale a (elliptic_directional_scale b x) =
  elliptic_directional_scale (a * b) x.
Proof.
rewrite !elliptic_directional_scaleE.
have hProj : B (x + ((b - 1) * B x e) *: e) e = b * B x e.
  rewrite (bilDl (inner_bilinear hB)) (bilZl (inner_bilinear hB)) hUnit.
  change (B x e + ((b - 1) * B x e) * 1 = b * B x e); ring.
rewrite hProj -addrA -scalerDl.
suff h : (b - 1) * B x e + (a - 1) * (b * B x e) = (a * b - 1) * B x e by rewrite h.
ring.
Qed.

(** Source for [elliptic_directional_scale_cancel]: the thin
    coordinate change in Federer 5.2.3, p. 534, is invertible.
    This is the hypothesis of linear change of variables in 2.7.16. *)
Lemma elliptic_directional_scale_cancel (a : R) :
  a != 0 -> cancel (elliptic_directional_scale a)
    (elliptic_directional_scale a^-1).
Proof.
move=> ha x.
by rewrite elliptic_directional_scale_comp mulVf // elliptic_directional_scaleE
  subrr mul0r scale0r addr0.
Qed.

(** Source for [elliptic_thin_normalized_derivative]: after
    rescaling the derivative of the thin test used in Federer
    5.2.3, p. 534, the longitudinal derivative has coefficient
    one and the transverse derivative has coefficient t. *)
Lemma elliptic_thin_normalized_derivative (t : R) (L : Hom X Y) :
  t != 0 ->
  t *: hom_comp L (elliptic_directional_scale t^-1) =
    hom_comp L P + t *: (L - hom_comp L P).
Proof.
move=> ht; apply: hom_ext=> x.
have hSub : (L - hom_comp L P) x = L x - L (P x).
  by rewrite -[(- hom_comp L P)%R]scaleN1r hom_addE hom_scaleE hom_compE scaleN1r.
rewrite hom_addE !hom_scaleE !hom_compE hSub elliptic_directional_scaleE.
have hD : L (x + ((t^-1 - 1) * B x e) *: e) =
    L x + (t^-1 - 1) *: L (P x).
  rewrite -scalerA.
  change (hom_as_linear L (x + (t^-1 - 1) *: P x) =
    hom_as_linear L x + (t^-1 - 1) *: hom_as_linear L (P x)).
  by rewrite linearD linearZ.
rewrite hD scalerDr scalerA.
have hFactor : t * (t^-1 - 1) = 1 - t by rewrite mulrBr mulfV // mulr1.
by rewrite hFactor scalerBl scale1r scalerBr addrCA.
Qed.
End DirectionalSqueeze.

(** MK2, Theorem 3.12. Apply the half-scale position estimates
    on both sides of the maximising parameter. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP RelativeClassUP.
From MK2 Require Import PositiveCosineZero BendingCurves BendingCurveProjection
  BendingTangentBall BendingHalfScale.
From MK2 Require Import BendingParameterChange.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section BendingRecenteredPositions.
Variables (R : realType) (n : nat).
Local Notation X := R^o.
Local Notation NX := (fun x : X => `|x|).
Local Notation hNX := (scalar_absolute_value_norm R).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation B := (@euclidean_inner_product R n).
Local Notation P := (@mk2_transverse_projection R n).
Local Notation D := (@mk2_interval_curve_derivative R n).
Local Notation pi := (@mk2_pi R).
Local Notation rel := (@norm_class_relative R X E NX N hNX hN).

(** The position region depends only on the line of the unit
    tangent. Reversal changes the sign of the longitudinal
    component and preserves the transverse projection. *)
Lemma mk2_bending_region_unit_multiple (u x : E) (t alpha : R) : `|alpha|= 1 ->
  mk2_bending_position_region (alpha*:u) t x <-> mk2_bending_position_region u t x.
Proof.
move=> hAlpha.
have hAlphaSq : alpha*alpha= 1.
  have he : (`|alpha|)^+2 = 1 by rewrite hAlpha expr1n.
  by rewrite -normrX (ger0_norm (sqr_ge0 _)) expr2 in he.
have hDot : B x (alpha*:u) = alpha*B x u by rewrite (bilZr (inner_bilinear hP)).
have hProj : P (alpha*:u) x = P u x.
  rewrite !mk2_transverse_projectionE hDot scalerA.
  by rewrite [alpha * B x u * alpha]mulrAC hAlphaSq mul1r.
rewrite /mk2_bending_position_region /mkset hDot hProj normrM hAlpha mul1r.
by split.
Qed.

(** Apply item 3.11 to the curve translated to its value at c
    and reparametrised with unit absolute slope. The class and
    speed bounds are those of the original compact interval. *)
Lemma mk2_bending_affine_position (a b p q c alpha t : R) (f : X -> E) :
  a < b -> p < q -> rel `[a,b] `[a,b] f 2%N ->
  (forall z, (`[a,b] : set X) z -> N (D a b f z)= 1 /\ N (D a b (D a b f) z)<= 1) ->
  (forall z, (`[p,q] : set X) z -> (`[a,b] : set X) (alpha*z+c)) ->
  `|alpha|= 1 -> (`[p,q] : set X) 0 -> (`[p,q] : set X) t -> 0 <= t -> t <= pi/2 ->
  mk2_bending_position_region (D a b f c) t (f (alpha*t+c)-f c).
Proof.
move=> hab hpq hRel hBounds hMap hAlpha h0 ht ht0 hQuarter.
pose F (z : X) := f (alpha*z+c)-f c.
have [hF hDerivs] := @mk2_bending_affine_parameter_fields R n a b p q c alpha f hab hpq hRel hMap.
have hZero : F 0=0 by rewrite /F mulr0 add0r subrr.
have hNewBounds z : (`[p,q] : set X) z -> 0 <= z -> z <= pi/2 ->
    N (D p q F z)= 1 /\ N (D p q (D p q F) z)<= 1.
  move=> hz _ _; have [hD hDD] := hDerivs z hz.
  rewrite hD hDD !inner_normZ normrM hAlpha !mul1r.
  exact: hBounds (alpha*z+c) (hMap z hz).
have [hStart _] := hDerivs 0 h0.
rewrite mulr0 add0r in hStart.
have hRegion := @mk2_bending_half_scale_position R n p q F
  hpq h0 hF hZero hNewBounds t ht ht0 hQuarter.
rewrite hStart in hRegion.
exact: (@mk2_bending_region_unit_multiple (D a b f c) (F t) t alpha hAlpha).1 hRegion.
Qed.

(** The two displacement bounds from the proof of 3.12, after
    translating by the curve value at s and taking parameter
    increment of either sign. *)
Lemma mk2_bending_positions_about_parameter (a b s z : R) (f : X -> E) :
  a < b -> rel `[a,b] `[a,b] f 2%N ->
  (forall t, (`[a,b] : set X) t -> N (D a b f t)= 1 /\ N (D a b (D a b f) t)<= 1) ->
  (`[a,b] : set X) s -> (`[a,b] : set X) z -> `|z-s| <= pi/2 ->
  mk2_bending_position_region (D a b f s) `|z-s| (f z-f s).
Proof.
move=> hab hRel hBounds hs hz hNear.
have /andP [has hsb] : a <= s <= b := hs.
have /andP [haz hzb] : a <= z <= b := hz.
case: (leP s z)=> hsz.
- have hpq : a-s < b-s by lra.
  have h0 : (`[a-s,b-s] : set X) 0.
    change (a-s <= 0 <= b-s); by rewrite subr_le0 subr_ge0 has hsb.
  have ht : (`[a-s,b-s] : set X) (z-s).
    change (a-s <= z-s <= b-s); by rewrite !lerD2r haz hzb.
  have hMap t : (`[a-s,b-s] : set X) t -> (`[a,b] : set X) (1*t+s).
    move=> hDomain; have /andP [hLow hHigh] : a-s <= t <= b-s := hDomain.
    change (a <= 1*t+s <= b); rewrite mul1r; apply/andP; split; lra.
  have hPos : 0 <= z-s by rewrite subr_ge0.
  rewrite (ger0_norm hPos) in hNear *.
  have hSign : `|(1:R)|= 1 by rewrite normr1.
  have h := @mk2_bending_affine_position a b (a-s) (b-s) s 1 (z-s) f
    hab hpq hRel hBounds hMap hSign h0 ht hPos hNear.
  by rewrite mul1r subrK in h.
- have hpq : s-b < s-a by lra.
  have h0 : (`[s-b,s-a] : set X) 0.
    change (s-b <= 0 <= s-a); by rewrite subr_le0 subr_ge0 hsb has.
  have ht : (`[s-b,s-a] : set X) (s-z).
    change (s-b <= s-z <= s-a); by rewrite !lerD2l !lerN2 hzb haz.
  have hMap t : (`[s-b,s-a] : set X) t -> (`[a,b] : set X) ((-1)*t+s).
    move=> ht'; have /andP [hLow hHigh] : s-b <= t <= s-a := ht'.
    change (a <= (-1)*t+s <= b); rewrite mulN1r; apply/andP; split; lra.
  have hPos : 0 <= s-z by rewrite subr_ge0 ltW.
  rewrite (distrC z s) (ger0_norm hPos) in hNear *.
  have hSign : `|(-1:R)|= 1 by rewrite normrN normr1.
  have h := @mk2_bending_affine_position a b (s-b) (s-a) s (-1) (s-z) f
    hab hpq hRel hBounds hMap hSign h0 ht hPos hNear.
  by rewrite mulN1r opprB subrK in h.
Qed.
End BendingRecenteredPositions.

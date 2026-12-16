(** MK2, Remark 3.7. An affine correction to an ambient smoothing
    fixes both endpoints and has vanishing size and slope. *)
From mathcomp Require Import all_boot all_order all_algebra boolp lra ring
  classical_sets reals topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormClassOneUP NormDifferentialUP
  NormDifferentialScalar NormDifferentialAffineLine NormDifferentialArithmetic
  NormClassOneLaws NormHigherCurveDerivativeUP NormedCurveDerivativeUP
  NormedAffineCurve.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IntrinsicCurveEndpointCorrection.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation hN := (inner_norm_real_norm hP).
Local Notation abs := (fun t : R^o => `|t|).

(** Source for [mk2_affine_corrected_curve_class]: the affine
    addition in the approximation in MK2 3.7, using the class-one
    differential calculus of Federer 3.1.1 and 3.1.11. *)
Lemma mk2_affine_corrected_curve_class (B V : R -> E) (u w : E) :
  norm_class_one abs N setT B ->
  (forall t, has_normed_curve_derivative N B t (V t)) ->
  norm_class_one abs N setT (fun t : R^o => B t+(u+t*:w)) /\
  (forall t, has_normed_curve_derivative N (fun t : R => B t+(u+t*:w)) t (V t+w)).
Proof.
move=> [D hD] hV.
pose L := @scalar_coefficient_linear_map R E w.
have hSum t : has_norm_differential abs N setT (fun s : R^o => B s+(u+s*:w)) t (D t+L).
  exact (@norm_differential_add R R^o E abs N hN setT B (fun s => u+s*:w)
    t (D t) L (@norm_class_one_differential R R^o E abs N setT B D hD t I)
    (@norm_affine_line_differential R E N hN u w t)).
split.
- exists (fun t => D t+L); constructor.
  + exact: (norm_everywhere_differentiable_class_zero hN (fun t _ => hSum t)).
  + by move=> t _; exact (hSum t).
  + move=> t _ e he.
    have [r [hr hBound]] := norm_class_one_continuity hD (a:=t) I he.
    exists r; split=> // h _ hh v.
    have heq : D (t+h)+L-(D t+L) = D (t+h)-D t.
      by rewrite opprD addrACA addrN addr0.
    by rewrite heq; exact: (hBound h I hh v).
- move=> t.
  have hDeriv := ((@norm_differential_real_source R E N hN setT B t (D t)).1
    (@norm_class_one_differential R R^o E abs N setT B D hD t I)).2.
  have hValue : D t 1 = V t := @punctured_norm_limit_unique R E N hN
    (fun s => s^-1*:(B (t+s)-B t)) (D t 1) (V t) hDeriv (hV t).
  have hCorrected := ((@norm_differential_real_source R E N hN setT _ t _).1 (hSum t)).2.
  rewrite hom_addE hValue in hCorrected.
  by change (has_normed_curve_derivative N (fun s => B s+(u+s*:w)) t (V t+1*:w))
    in hCorrected; rewrite scale1r in hCorrected.
Qed.

(** Source for [mk2_smoothing_prescribe_endpoints]: the affine
    endpoint correction in MK2 3.7. It gives the same endpoints
    as the original curve, with the uniform size and derivative
    errors explicitly bounded by the smoothing error. *)
Theorem mk2_smoothing_prescribe_endpoints (C B V : R -> E) (a b L e : R) :
  a < b -> 0 <= L -> 0 < e ->
  norm_class_one abs N setT B ->
  (forall t, has_normed_curve_derivative N B t (V t)) ->
  (forall t u, N (B t-B u) <= L*`|t-u|) ->
  (forall t, N (B t-C t) <= L*e) ->
  exists (F : R -> E) (w : E),
    norm_class_one abs N setT F /\
    (forall t, has_normed_curve_derivative N F t (V t+w)) /\
    F a = C a /\ F b = C b /\
    (forall t u, N (F t-F u) <= (L+N w)*`|t-u|) /\
    (forall t, a <= t <= b -> N (F t-C t) <= 4*(L*e)) /\
    N w <= (2*(L*e))/(b-a).
Proof.
move=> hab hL he hClass hDeriv hLip hError.
pose u := C a-B a.
pose v := C b-B b.
pose w := (b-a)^-1*:(v-u).
pose F := fun t => B t+((u-a*:w)+t*:w).
have hD : 0 < b-a by rewrite subr_gt0.
have hU : N u <= L*e by rewrite /u -[C a-B a]opprB inner_normN; exact: hError.
have hV : N v <= L*e by rewrite /v -[C b-B b]opprB inner_normN; exact: hError.
have hW : N w <= (2*(L*e))/(b-a).
  rewrite /w inner_normZ ger0_norm; last by rewrite invr_ge0 (ltW hD).
  rewrite [2*(L*e)/(b-a)]mulrC; apply: ler_wpM2l; first by rewrite invr_ge0 (ltW hD).
  have hNeg : N (-u) <= L*e by rewrite inner_normN.
  rewrite mulr_natl mulr2n.
  exact: le_trans (inner_norm_triangle hP v (-u)) (lerD hV hNeg).
have hForm t : F t = B t+(u+(t-a)*:w).
  rewrite /F; congr (B t + _).
  by rewrite [(t-a)*:w]scalerBl [(t*:w-a*:w)]addrC addrA.
have [hFC hFD] := mk2_affine_corrected_curve_class (u-a*:w) w hClass hDeriv.
exists F,w; split; first exact hFC.
split; first exact hFD.
split; first by rewrite hForm subrr scale0r addr0 /u addrCA subrr addr0.
split.
  rewrite hForm /w scalerA mulfV; last by rewrite (gt_eqF hD).
  by rewrite scale1r [u+(v-u)]addrC subrK /v addrC subrK.
split.
  move=> t s.
  have hDiff : F t-F s = (B t-B s)+(t-s)*:w.
    by rewrite /F opprD addrACA affine_curve_increment.
  rewrite hDiff; apply: le_trans (inner_norm_triangle _ _ _) _.
  rewrite mulrDl inner_normZ [X in _ <= _+X]mulrC.
  exact: lerD (hLip t s) (lexx _).
split; last exact hW.
move=> t /andP [hat htb].
rewrite hForm addrAC; apply: le_trans (inner_norm_triangle _ _ _) _.
apply: le_trans (lerD (hError t) (inner_norm_triangle _ _ _)) _.
rewrite inner_normZ ger0_norm; last by rewrite subr_ge0.
have hdt : 0 <= t-a by rewrite subr_ge0.
have hle : t-a <= b-a := lerD htb (lexx (-a)).
have hTmp := le_trans (ler_wpM2r (inner_norm_nonnegative hP w) hle)
  (ler_wpM2l (ltW hD) hW).
have hEqual : (b-a)*(2*(L*e)/(b-a)) = 2*(L*e).
  by field; rewrite (gt_eqF hD).
rewrite hEqual in hTmp.
apply: le_trans (lerD (lexx (L*e)) (lerD hU hTmp)) _.
by lra.
Qed.
End IntrinsicCurveEndpointCorrection.

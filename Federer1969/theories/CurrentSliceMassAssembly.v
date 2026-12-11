(** Federer (1969), 4.2.1, p. 395: passage from the fixed-radius
    estimate and weak slice approximation to the exact positive-radius
    lower-limit mass estimate.  Zero Lipschitz constants and both
    infinities are handled explicitly. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentDomain CurrentSpaces CurrentMassSealed CurrentWeakSequenceLimit
  CurrentMassWeakLowerLimit CurrentWeightedApproximationMassLimit
  CurrentMassBasic ExtendedRealOrderLimit ExtendedRealReciprocalBounds
  PositiveRadiusLimits PositiveRadiusLimitBounds
  RealLatticeTruncationLimits PositiveRightOrderLimit CurrentSliceLimitAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_slice_scaled_reciprocal_error]: the numerical
    error in the limiting mass estimate of 4.2.1, p. 395. *)
Lemma current_slice_scaled_reciprocal_error (R:realType) (c q e:R):
  0<e->exists N,forall i,(N<=i)%N->
    `|c*(q+(i.+1%:R:R)^-1)-c*q|<e.
Proof.
move=>he.
have hDen:0<`|c|+1 by rewrite addrC ltr_pwDl // normr_ge0.
have hDelta:0<e/(`|c|+1) by rewrite divr_gt0.
have [N hN]:=positive_reciprocal_nat_small hDelta.
exists N=>i hi.
have hDiff:c*(q+(i.+1%:R:R)^-1)-c*q=c*(i.+1%:R:R)^-1 by ring.
have hRecipPos:0<(i.+1%:R:R)^-1 by rewrite invr_gt0 ltr0n.
rewrite hDiff normrM (ger0_norm (ltW hRecipPos)).
have hMono:((i.+1%:R:R)^-1<=(N.+1%:R:R)^-1).
  exact:(@positive_reciprocal_nat_antitone R N i hi).
have hLe:=ler_wpM2l (normr_ge0 c) hMono.
apply:le_lt_trans hLe _.
have hCNonnegative:0<=`|c| :=normr_ge0 c.
have hNScaled:=ler_wpM2l hCNonnegative (ltW hN).
have hAbsLt:`|c|<`|c|+1 by rewrite ltrDl ltr01.
have hDeltaScaled:`|c|*(e/(`|c|+1))<
  (`|c|+1)*(e/(`|c|+1)) by rewrite ltr_pM2r //.
have hDenom:(e/(`|c|+1))*(`|c|+1)=e by rewrite divfK ?gt_eqF.
have hCancel:(`|c|+1)*(e/(`|c|+1))=e by rewrite mulrC hDenom.
rewrite hCancel in hDeltaScaled.
exact:le_lt_trans hNScaled hDeltaScaled.
Qed.

Section CurrentSliceRadialWeakLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n m:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU:clear implicits.
Local Notation C:=(fun k=>@current_space R h2 n U hU k).
Local Notation M:=(@CurrentMass.value R h2 n m U hU).
Variable target:C m.
Variable Q:forall h:R,0<h->C m.
Variable f:R->\bar R.
Variable L:R.
Hypothesis hL:0<=L.
Hypothesis hNonnegative:forall h:R,0<h->(0<=f h)%E.
Hypothesis hMass:forall (h:R) (hh:0<h),(M (@Q h hh)<=L%:E*f h)%E.
Hypothesis hWeak:forall (rho:nat->R)
  (hRho:forall i,0<rho i<(i.+1%:R:R)^-1),
  @is_current_weak_sequence_limit R h2 n m U hU
    (fun i=>@Q (rho i) (andP (hRho i)).1) target.

(** Source for [current_slice_radial_weak_lower_bound]: weak lower
    semicontinuity converts the family of fixed-radius bounds into the
    radial lower-limit bound used in 4.2.1, p. 395. *)
Theorem current_slice_radial_weak_lower_bound:
  (M target<=L%:E*positive_radius_lower_limit f)%E.
Proof.
pose q:=positive_radius_lower_limit f.
change (M target<=L%:E*q)%E.
have hq:(0<=q)%E by apply:positive_radius_lower_nonnegative.
case:(eqVneq L 0)=>hZero.

- subst L.
  pose rho:nat->R:=fun i=>(i.+2%:R:R)^-1.
  have hRho i:0<rho i<(i.+1%:R:R)^-1.
    rewrite /rho;apply/andP;split.
    - by rewrite invr_gt0 ltr0n.
    - by rewrite ltf_pV2 ?posrE ?ltr0n // ltr_nat ltnSn.
  pose P:=fun i=>@Q (rho i) (andP (hRho i)).1.
  have hPWeak:@is_current_weak_sequence_limit R h2 n m U hU P target.
    exact:hWeak hRho.
  have hBound i:(M (P i)<=0)%E.
    have hFixed:=@hMass (rho i) (andP (hRho i)).1.
    by rewrite mul0e in hFixed.
  have hLimit:(M target<=0)%E.
    exact:(@current_mass_weak_closed_bound R h2 n m U hU P target 0 0%N
      hPWeak (fun i _=>hBound i)).
  by rewrite mul0e.
have hPositive:0<L by rewrite lt_neqAle eq_sym hZero hL.
case hQ:q=>[v| |].
- have [rho [hRho hUpper]]:=@current_slice_lower_limit_select_radii R f v hQ.
  pose P:=fun i=>@Q (rho i) (andP (hRho i)).1.
  have hPWeak:@is_current_weak_sequence_limit R h2 n m U hU P target.
    exact:hWeak hRho.
  have hBound i:(M (P i)<=(L*(v+(i.+1%:R:R)^-1))%:E)%E.
    apply:le_trans (@hMass (rho i) (andP (hRho i)).1) _.
    rewrite EFinM.
    apply:lee_wpmul2l;first by rewrite lee_fin ltW.
    exact:ltW (hUpper i).
  apply:(@current_mass_weak_convergent_bounds R h2 n m U hU P target
    hPWeak (fun i=>L*(v+(i.+1%:R:R)^-1)) (L*v) hBound).
  move=>e he;exact:current_slice_scaled_reciprocal_error he.
- by rewrite mulry gtr0_sg // mul1e;exact:leey.
- exfalso.
  have hProper:(-oo<q)%E:=lt_le_trans (@ltNy0 R) hq.
  by rewrite hQ ltxx in hProper.
Qed.
End CurrentSliceRadialWeakLimit.

(** A nonnegative right-hand zero limit restricts to every positive
    sequence bounded by the natural reciprocals. *)
Lemma current_slice_positive_right_zero_sequence
    (R:realType) (v:R->\bar R) (rho:nat->R):
  (forall h,0<h->(0<=v h)%E)->
  (forall i,0<rho i<(i.+1%:R:R)^-1)->
  (forall b,(0<b)%E->exists d:R,0<d /\
    forall h,0<h->h<d->(v h<b)%E)->
  extended_order_limit (fun i=>v (rho i)) 0.
Proof.
move=>hNonnegative hRho hLimit;split.
- move=>a ha;exists 0%N=>i _.
  exact:lt_le_trans ha (@hNonnegative (rho i) (andP (hRho i)).1).
- move=>b hb;have [d [hd hD]]:=hLimit b hb.
  have [N hN]:=positive_reciprocal_nat_small hd.
  exists N=>i hi.
  apply:hD;first exact:(andP (hRho i)).1.
  have hMid:rho i<(N.+1%:R:R)^-1.
    exact: lt_le_trans (andP (hRho i)).2
      (@positive_reciprocal_nat_antitone R N i hi).
  exact: lt_trans hMid hN.
Qed.

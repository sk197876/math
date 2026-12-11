(** Supporting scalar comparisons for Federer (1969), 4.2.1, p. 395.
    The positive-radius lower limit is compared with a lower limit along
    positive radii tending to zero.  Positive finite scalar multiplication
    commutes with the original infima and lower limits, including both
    infinities and empty index families. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import ExtendedRealBoundsUP ExtendedRealBounds
  PositiveScalarExtendedSupremum ExtendedLowerLimitUP ExtendedLowerLimit
  PositiveRadiusLimits SequencePowerBounds.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Local Open Scope ereal_scope.

Section CurrentSliceLimitAlgebra.
Variable R:realType.

(** Source for [current_slice_infimum_positive_scale]: supporting scalar
    normalization in the second lower-semicontinuity argument of Federer
    4.2.1, p. 395. *)
Lemma current_slice_infimum_positive_scale (A:set (\bar R)) (c:R):(0<c)%R->
  extended_real_inf ((fun z:(\bar R)=>c%:E*z) @` A)=
    c%:E*extended_real_inf A.
Proof.
move=>hc;pose S:=extended_real_inf ((fun z:(\bar R)=>c%:E*z) @` A).
have hcE:(0<=c%:E)%E by rewrite lee_fin ltW.
have hLower:(c%:E*extended_real_inf A<=S)%E.
  apply:extended_real_inf_greatest=>z [x hx <-].
  exact:@lee_wpmul2l (c%:E) hcE _ _ (extended_real_inf_lower hx).
have hUnscaled:((c^-1)%:E*S<=extended_real_inf A)%E.
  apply:extended_real_inf_greatest=>z hz.
  have hScaled:S<=c%:E*z.
    have hMember:((fun w:(\bar R)=>c%:E*w) @` A) (c%:E*z).
      by exists z.
    exact:extended_real_inf_lower hMember.
  have hInvNonnegative:(0<=(c^-1)%:E)%E.
    rewrite lee_fin invr_ge0;exact:ltW hc.
  have h:=lee_wpmul2l hInvNonnegative hScaled.
  by rewrite muleA -EFinM mulVf ?gt_eqF // mul1e in h.
have hUpper:(S<=c%:E*extended_real_inf A)%E.
  have h:=lee_wpmul2l hcE hUnscaled.
  by rewrite muleA -EFinM mulfV ?gt_eqF // mul1e in h.
by apply/eqP;rewrite eq_le hUpper hLower.
Qed.

(** Source for [current_slice_lower_limit_sequence_comparison]: the direct
    liminf as h tends to zero from above in Federer 4.2.1 is bounded by the
    lower limit along positive radii tending to zero. *)
Theorem current_slice_lower_limit_sequence_comparison (f:R->\bar R)
    (rho:nat->R):(forall i,(0<rho i)%R)->
  (forall e:R,(0<e)%R->exists N,forall i,(N<=i)%N->(rho i<e)%R)->
  positive_radius_lower_limit f<=(extended_lower_limit (fun i=>f (rho i)))%E.
Proof.
move=>hPositive hSmall;rewrite /positive_radius_lower_limit.
apply:extended_real_sup_least=>b [e [he ->]].
have[N hN]:=hSmall e he.
apply:(@extended_lower_limit_eventual_bound R (fun i=>f (rho i))
  (extended_lower_limit (fun i=>f (rho i)))
  (extended_real_inf (positive_radius_values f e))
  (extended_lower_limit_laws _)).
exists N=>i hNi;apply:extended_real_inf_lower.
exists (rho i);split=>//;by apply/andP;split;[exact:hPositive|exact:hN].
Qed.

(** Source for [current_slice_lower_limit_positive_scale]: a positive finite
    scalar factors through the direct right-hand lower limit.  In particular,
    zero and infinite values are retained literally. *)
Theorem current_slice_lower_limit_positive_scale (f:R->\bar R) (c:R):(0<c)%R->
  positive_radius_lower_limit (fun r=>c%:E*f r)=
    c%:E*positive_radius_lower_limit f.
Proof.
move=>hc;have hcE:0<=c%:E by rewrite lee_fin ltW.
have hImage e:((fun z:(\bar R)=>c%:E*z) @` positive_radius_values f e)=
    positive_radius_values (fun r:R=>c%:E*f r) e.
  have hVal (g:R->\bar R):positive_radius_values g e=g @` [set t|(0<t<e)%R].
    apply/seteqP;split.
    - move=>z [t [ht ->]];by exists t.
    - move=>z [t ht <-];by exists t.
  have hComp:(fun r:R=>c%:E*f r)=
      ((fun z:(\bar R)=>c%:E*z) \o f) by [].
  rewrite (hVal f) (hVal (fun r:R=>c%:E*f r)).
  by rewrite image_comp -hComp.
have hLower:c%:E*positive_radius_lower_limit f<=
    positive_radius_lower_limit (fun r=>c%:E*f r).
  rewrite /positive_radius_lower_limit
    -(@extended_real_sup_positive_scalar R
      [set b|exists e:R,(0<e)%R /\ b=extended_real_inf (positive_radius_values f e)] c hc).
  apply:extended_real_sup_least=>b [a [e [he ->] <-]].
  rewrite -current_slice_infimum_positive_scale // hImage.
  apply:extended_real_sup_upper;by exists e.
apply/eqP;rewrite eq_le hLower andbT.
rewrite /positive_radius_lower_limit
  -(@extended_real_sup_positive_scalar R
    [set b|exists e:R,(0<e)%R /\ b=extended_real_inf (positive_radius_values f e)] c hc).
apply:extended_real_sup_least=>b [e [he ->]].
apply:extended_real_sup_upper.
exists (extended_real_inf (positive_radius_values f e));first by exists e.
by rewrite -current_slice_infimum_positive_scale // hImage.
Qed.

(** Source for [current_slice_extended_lower_limit_positive_scale]: the
    corresponding finite positive scalar law for the already specified
    ordinary lower limit of a sequence. *)
Theorem current_slice_extended_lower_limit_positive_scale (u:nat->\bar R)
    (c:R):(0<c)%R->extended_lower_limit (fun n=>c%:E*u n)=
      c%:E*extended_lower_limit u.
Proof.
move=>hc;have hcE:0<=c%:E by rewrite lee_fin ltW.
have hLimit v:extended_lower_limit v=
    extended_real_sup (extended_eventual_lower_bounds v).
  apply:extended_real_supremum_unique;first exact:extended_lower_limit_laws _.
  constructor;[exact:extended_real_sup_upper|exact:extended_real_sup_least].
rewrite (hLimit R u) (hLimit R (fun n=>c%:E*u n))
  -(@extended_real_sup_positive_scalar R (extended_eventual_lower_bounds u) c hc).
congr extended_real_sup.
apply/seteqP;split.
- move=>b [N hN].
  have hInvNonnegative:(0<=(c^-1)%:E)%E.
    rewrite lee_fin invr_ge0;exact:ltW hc.
  have hMember:extended_eventual_lower_bounds u ((c^-1)%:E*b).
    exists N=>n hNn.
    have h:=lee_wpmul2l hInvNonnegative (hN n hNn).
    by rewrite muleA -EFinM mulVf ?gt_eqF // mul1e in h.
  have hImage:((fun z:(\bar R)=>c%:E*z) @`
    extended_eventual_lower_bounds u) (c%:E*((c^-1)%:E*b)).
    by apply:imageP;exact:hMember.
  by rewrite muleA -EFinM mulfV ?gt_eqF // mul1e in hImage.
- move=>b [a [N hN] <-].
  exists N=>n hNn.
  exact:@lee_wpmul2l (c%:E) hcE _ _ (hN n hNn).
Qed.

(** Source for [current_slice_lower_limit_small_frequently]: values below
    every strict bound on the direct lower limit occur on every positive
    neighbourhood of zero.  This supplies the minimising radii used at the
    end of the mass proof of Federer 4.2.1, p. 395. *)
Theorem current_slice_lower_limit_small_frequently (f:R->\bar R) b:
  positive_radius_lower_limit f<b->forall d:R,(0<d)%R->exists r,
    (0<r<d)%R /\f r<b.
Proof.
move=>hLimit d hd;apply:contrapT=>hNone.
have hLower:b<=extended_real_inf (positive_radius_values f d).
  apply:extended_real_inf_greatest=>y [r [hr ->]].
  rewrite leNgt;apply/negP=>hSmall;apply:hNone;by exists r.
have hBelow:=le_trans hLower (positive_radius_lower_ge_level f hd).
have hFalse:=lt_le_trans hLimit hBelow;by rewrite ltxx in hFalse.
Qed.

(** Source for [current_slice_lower_limit_select_radii]: choice of positive
    radii below the reciprocal sequence whose values approach a finite
    positive-radius lower limit from above. *)
Theorem current_slice_lower_limit_select_radii (f:R->\bar R) q:
  positive_radius_lower_limit f=q%:E->exists rho:nat->R,
    (forall i,(0<rho i< (i.+1%:R:R)^-1)%R) /\
    forall i,f (rho i)<(q+(i.+1%:R:R)^-1)%:E.
Proof.
move=>hLimit.
have hExists i:exists r,(0<r< (i.+1%:R:R)^-1)%R /\
    f r<(q+(i.+1%:R:R)^-1)%:E.
  apply:current_slice_lower_limit_small_frequently;last first.
    by rewrite invr_gt0 ltr0n.
  rewrite hLimit lte_fin ltrDl;by rewrite invr_gt0 ltr0n.
exists (fun i=>projT1 (cid (hExists i)));split.
- move=>i;exact:(projT2 (cid (hExists i))).1.
- move=>i;exact:(projT2 (cid (hExists i))).2.
Qed.

End CurrentSliceLimitAlgebra.

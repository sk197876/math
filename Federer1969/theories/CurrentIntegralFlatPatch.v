(** Federer (1969), 4.3.16, p. 456. Patch compact integral-flat
    representatives over a compact preimage. Use each cut only
    on a difference of two integral-flat currents. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws CoveringFamilyUP MetricClosedBalls MetricOpenShrinking
  EuclideanNormClosedBalls SmoothCompactSet CompactFiniteCover
  Hom CurrentSpaces CurrentGermLocalGroup IntegralCurrentClassesUP IntegralCurrentUnionGroups
  CurrentSupportLinearUnion CurrentSupportNegate CurrentSupportAgreement
  TopologicalGroupUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntegralFlatPatch.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Spt := (@current_support R h2 n U hU m).
Local Notation Chain := (@is_integral_flat_current R h2 n U hU m).
Local Notation Group := (@integral_flat_current_union_subgroup R h2 n m U hU).
Local Notation LocalChain := (@is_locally_integral_flat_current R h2 n U hU m).
Local Notation Index := (smooth_compact_set hNX U).

Local Lemma integral_flat_patch_support_add (A B : C) :
  Spt (A+B) `<=` Spt A `|` Spt B.
Proof.
have h := @current_support_linear_union R h2 n m U hU 1 A B.
by rewrite scale1r in h.
Qed.

(** Source for [integral_flat_patch_step]: the compact patch
    used for the proper map in Federer 4.3.16, p. 456. The
    compact model condition is the germ condition of 4.1.24,
    p. 381. Cut only the mismatch [S-Q] on the new patch. *)
Local Lemma integral_flat_patch_step (T Q S E : C) (A B W : set XT) :
  Spt (T-Q) `<=` ~` A -> Spt (T-S) `<=` ~` W -> B `<=` W ->
  Spt (S-Q-E) `<=` ~` B -> Spt E `<=` Spt (S-Q) `&` W ->
  Spt (T-(Q+E)) `<=` ~` (A `|` B).
Proof.
move=> hA hW hBW hBE hE x hx [hxA|hxB].
- have e : T-(Q+E) = (T-Q)+(-E) by rewrite opprD addrA.
  rewrite e in hx.
  case: (integral_flat_patch_support_add hx)=> hxQ; first exact: hA x hxQ hxA.
  have hxE : Spt E x by move: hxQ; rewrite current_support_negate.
  have [hxD hxW] := hE x hxE.
  have eD : S-Q = (T-Q) + (-(T-S)).
    by rewrite opprB [S - T]addrC addrACA subrr add0r [(-Q)+S]addrC.
  rewrite eD in hxD.
  case: (integral_flat_patch_support_add hxD)=> hxPart; first exact: hA x hxPart hxA.
  have hxS : Spt (T-S) x by move: hxPart; rewrite current_support_negate.
  exact: hW x hxS hxW.
- have e : T-(Q+E) = (T-S)+(S-Q-E) by rewrite opprD !addrA subrK.
  rewrite e in hx.
  case: (integral_flat_patch_support_add hx)=> hxQ.
  + exact: hW x hxQ (hBW x hxB).
  + exact: hBE x hxQ hxB.
Qed.

(** Source for [integral_flat_compact_germ_from_cuts]: the compact
    preimage argument for Federer 4.3.16, p. 456. Shrink the
    neighbourhoods of the pointwise representatives of 4.1.24,
    p. 381, then take a finite subcover and patch one at a time. *)
Lemma integral_flat_compact_germ_from_cuts (T : C) (K : Index) :
  (forall (D : C) (J : Index) (W : set XT), Chain D -> open W ->
    smooth_compact_carrier J `<=` W -> W `<=` U ->
    exists E : C, Chain E /\ Spt E `<=` Spt D `&` W /\
    Spt (D-E) `<=` ~` (smooth_compact_carrier J)) ->
  LocalChain T -> exists S : C,
    Chain S /\ Spt (T-S) `<=` ~` (smooth_compact_carrier K).
Proof.
move=> hCut hT.
pose A := smooth_compact_carrier K.
have hLoc x : A x -> exists (S : C) (W : set XT) (J : Index) (O : set XT),
    Chain S /\ open W /\ W `<=` U /\ O x /\ open O /\
    O `<=` smooth_compact_carrier J /\ smooth_compact_carrier J `<=` W /\
    Spt (T-S) `<=` ~` W.
  move=> hx.
  have hxU := smooth_compact_in_domain K x hx.
  have [S [hS hOff]] := hT x hxU.
  have [W [hW [hxW [hWU hAgree]]]] :=
    @current_agreement_near_point R h2 n m U hU T S x hxU hOff.
  have [r [hr hRW]] := @metric_open_contains_closed_ball R XT W x hW hxW.
  pose B := @metric_closed_ball R XT x r.
  pose O := @metric_open_ball R XT x r.
  have hB := @euclidean_norm_closed_ball_compact R n x r.
  have hBU : B `<=` U := subset_trans hRW hWU.
  pose J := @Build_smooth_compact_set R X NX hNX U B hBU hB.
  exists S, W, J, O; repeat split=> //.
  - by rewrite /O /metric_open_ball /= mdistxx.
  - exact: metric_open_ball_open.
  - by move=> y hy; exact: ltW hy.
  - by move=> y hy; exact: (@current_support_difference_agreement R h2 n m U hU
      T S W hW hAgree y hy).2.
pose I := set_type A.
have [S hS] := choice (fun i : I => @hLoc (set_val i) (set_valP i)).
have [W hW] := choice hS.
have [J hJ] := choice hW.
have [O hO] := choice hJ.
have hCover : A `<=` \bigcup_(i in [set: I]) O i.
  move=> x hx; pose i : I := exist _ x (introT (asboolP _) hx).
  exists i; first exact: Logic.I.
  exact: (hO i).2.2.2.1.
have hOpen i : setT i -> open (O i) := fun _ => (hO i).2.2.2.2.1.
have [idx _ hIdx] := compact_open_finite_cover (smooth_compact_is_compact K) hOpen hCover.
have hPatch (q : seq I) : exists Q : C, Chain Q /\
    forall x, (exists i, i \in q /\ O i x) -> ~ Spt (T-Q) x.
  elim: q=> [|i q [Q [hQ hQagree]]].
  - exists 0; split; first exact: subgroup_unit Group.
    by move=> x [j [hj _]]; rewrite in_nil in hj.
  have [hSi [hWi [hWUi [_ [_ [hOJ [hJW hAway]]]]]]] := hO i.
  have hDQ := subgroup_mul Group hSi (subgroup_inv Group hQ).
  have [E [hE [hES hDE]]] := hCut (S i-Q) (J i) (W i) hDQ hWi hJW hWUi.
  exists (Q+E); split; first exact: (@subgroup_mul C _ _ _ Chain Group Q E hQ hE).
  move=> x [j [hj hx]] hSpt.
  have hSpt' := @integral_flat_patch_step T Q (S i) E
    [set x | exists j, j \in q /\ O j x] (O i) (W i)
    (fun y hy h => hQagree y h hy) hAway (subset_trans hOJ hJW)
    (fun y hy h => hDE y hy (hOJ y h)) hES x hSpt.
  move: hj; rewrite in_cons=> /orP [/eqP e|hj].
  - by apply: hSpt'; right; rewrite -e.
  - by apply: hSpt'; left; exists j.
have [Q [hQ hQA]] := hPatch (enum_fset idx).
exists Q; split=> // x hx hXA.
refine (@hQA x _ hx).
have [i hi hXi] := hIdx x hXA.
exists i; split=> //.
Qed.
End CurrentIntegralFlatPatch.

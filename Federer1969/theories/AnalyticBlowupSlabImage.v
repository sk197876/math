(** Federer (1969), 4.3.18, p. 459. The proper spatial image
    preserves the slab difference and its boundary, by 4.1.7,
    p. 359. This gives the compact rectifiable witnesses for
    the local flat estimate of the rescaled current. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  EuclideanBlockLinearMaps CurrentSpaces CurrentMassSealed CurrentEuclideanLinearSmooth
  CurrentBoundary CurrentSupportGeometry CurrentSupportLinearUnion CurrentSupportNegate CurrentPushforwardSealed
  CurrentPushforwardCongruence CurrentPushforwardLinear CurrentPushforwardBoundary
  CurrentProperSupport CurrentProperSupportLinear IntegralCurrentClassesUP
  AnalyticBlowupSlabProjection LocalFlatCurrentNeighbourhood.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupSlabImage.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation d := (1+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R i))).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range := (fun (_ : X d) (_ : True) => (Logic.I : True)).
Local Notation C i j := (@current_space R h2 i (Full i) (hFull i) j).
Local Notation spt := (@current_support R h2 n (Full n) (hFull n) m).
Local Notation bd i := (@current_boundary R h2 i m (Full i) (hFull i)).
Local Notation M j := (@CurrentMass.value R h2 d j (Full d) (hFull d)).
Local Notation Rect j := (@is_rectifiable_current R h2 d (Full d) (hFull d) j).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation hq := (@current_euclidean_linear_smooth R d n q (Full d) (hFull d)).
Local Notation Proper j P := (@is_current_proper_on_support R h2 d n j
  (Full d) (hFull d) (Full n) P q Range).
Local Notation Img j P hp := (@CurrentPushforward.value R h2 d n j
  (Full d) (Full n) (hFull d) (hFull n) P q Range hq hp).

(** Source for [analytic_blowup_slab_image]: push the boundary
    decomposition in Federer 4.3.18, p. 459, to the spatial target. *)
Lemma analytic_blowup_slab_image (S P A : C d m) (B : C d m.+1)
    (hS : Proper m S) (hP : Proper m P) (hA : Proper m A) (hB : Proper m.+1 B) :
  S+P = bd d B-A -> Img m S hS+Img m P hP = bd n (Img m.+1 B hB)-Img m A hA.
Proof.
move=> e.
pose hBd := @current_pushforward_boundary_proper R h2 d n m (Full d) (Full n)
  (hFull d) B q Range hB.
pose L := 1 *: S+P.
pose D := (-1:R) *: A+bd d B.
have eLD : L = D by rewrite /L /D scale1r scaleN1r [(-A+_)]addrC; exact: e.
pose hL := @current_proper_support_linear R h2 d n m (Full d) (hFull d) (Full n) q Range 1 S P hS hP.
pose hD := @current_proper_support_linear R h2 d n m (Full d) (hFull d) (Full n) q Range (-1) A (bd d B) hA hBd.
have eI := @current_pushforward_current_congruence R h2 d n m (Full d) (Full n) (hFull d) (hFull n)
  q Range hq L D hL hD eLD.
have eL := @current_pushforward_linear R h2 d n m (Full d) (Full n) (hFull d) (hFull n)
  q Range hq 1 S P hS hP hL.
have eD := @current_pushforward_linear R h2 d n m (Full d) (Full n) (hFull d) (hFull n)
  q Range hq (-1) A (bd d B) hA hBd hD.
change (Img m L hL = 1 *: Img m S hS + Img m P hP) in eL.
change (Img m D hD = (-1:R) *: Img m A hA + Img m (bd d B) hBd) in eD.
have eB := @current_pushforward_boundary R h2 d n m (Full d) (Full n)
  (hFull d) (hFull n) B q Range hq hB.
change (bd n (Img m.+1 B hB) = Img m (bd d B) hBd) in eB.
rewrite eL eD scale1r scaleN1r -eB in eI.
by rewrite [bd n (Img m.+1 B hB) - _]addrC.
Qed.

(** Source for [analytic_blowup_slab_estimate]: Federer 4.3.18,
    p. 459. The trace and slice may agree only on the chosen
    spatial neighbourhood. Their two support errors then miss
    that neighbourhood after addition. *)
Theorem analytic_blowup_slab_estimate (S P A : C d m) (B : C d m.+1)
    (hS : Proper m S) (hP : Proper m P) (hA : Proper m A) (hB : Proper m.+1 B)
    (T Q : C n m) (W : set (XT n)) (δ : R) :
  Rect m A -> Rect m.+1 B -> S+P = bd d B-A ->
  (M m A+M m.+1 B < δ%:E)%E ->
  spt (T-Img m S hS) `<=` ~` W -> spt (Img m P hP-Q) `<=` ~` W ->
  @local_flat_current_near R h2 n m (Full n) (hFull n) W δ (T+Q).
Proof.
move=> hRA hRB e hMass hT hQ.
apply: (@analytic_blowup_slab_projection_near R h2 n m A B hRA hRB hA hB W δ (T+Q) hMass).
rewrite -(analytic_blowup_slab_image hS hP hA hB e).
have eGroup (x y z v : C n m) : (x+y)-(z+v)=(x-z)+(y-v).
  by rewrite opprD addrACA.
rewrite eGroup.
have hLin := @current_support_linear_union R h2 n m (Full n) (hFull n) 1
  (T-Img m S hS) (Q-Img m P hP).
rewrite scale1r in hLin.
have eN : Q-Img m P hP = -(Img m P hP-Q) by rewrite opprB.
move=> x hx; case: (hLin x hx); first exact: hT x.
by rewrite eN current_support_negate; exact: hQ x.
Qed.
End AnalyticBlowupSlabImage.

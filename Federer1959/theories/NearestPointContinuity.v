(** Federer (1959), 4.8(4), pp. 434 and 436–437. The
    nearest-point map is continuous on its domain of
    uniqueness. Follow the compact subsequence argument. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric RealNormUP InnerNearestUP
  PartialFunctionUP PartialFunctionExtensionSealed MetricSubsetBackground MetricClosedBalls
  EuclideanClosedBallCompact EllipticCompactSubsequence.
From Federer1959 Require Import NearestPointDisplacements ReachDefinition DistanceLipschitz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NearestPointContinuity.
Variables (R : realType) (n : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation E := (inner_metric_space hP).
Local Notation N := (inner_norm hP).

Definition federer1959_nearest_point_graph (A : set E) : partial_function E E.
Proof.
refine (@Build_partial_function E E (fun x y=>federer1959_unique_nearest A x y) _).
move=> x y z [_ hY] [hZ _]; exact: esym (hY _ hZ).
Defined.

Definition federer1959_nearest_point (A : set E) : E->E :=
  @PartialFunctionExtension.value E E (federer1959_nearest_point_graph A) 0.

Lemma federer1959_nearest_point_specification (A : set E) (x : E) :
  federer1959_unp A x -> federer1959_unique_nearest A x (federer1959_nearest_point A x).
Proof.
move=> [y hy].
have he := @PartialFunctionExtension.laws E E (federer1959_nearest_point_graph A) 0 x y hy.
by rewrite /federer1959_nearest_point he.
Qed.

Local Lemma reciprocal_nat_eventually_small (eps : R) : 0<eps ->
  exists k : nat, forall j, (k<=j)%N -> (j.+1%:R:R)^-1<eps.
Proof.
move=> he; pose k := Num.bound eps^-1.
exists k=> j hj.
have hInv : 0<eps^-1 by rewrite invr_gt0.
have hk : eps^-1<(k%:R:R) := archi_boundP (ltW hInv).
have hJ : (0:R)<j.+1%:R by rewrite ltr0n.
have hlt : eps^-1<(j.+1%:R:R).
  have hjS : (k%:R : R) <= j.+1%:R by rewrite ler_nat; exact: leqW hj.
  exact: lt_le_trans hk hjS.
rewrite -div1r ltr_pdivrMr //.
by move: hlt; rewrite -div1r ltr_pdivrMr // mulrC.
Qed.

Lemma federer1959_4_8_4_nearest_point_continuous_at (A : set E) (x : E) :
  closed A -> A !=set0 -> federer1959_unp A x ->
  forall eps : R, 0<eps -> exists r : R, 0<r /\
    forall y, federer1959_unp A y -> mdist x y<r ->
      mdist (federer1959_nearest_point A x) (federer1959_nearest_point A y)<eps.
Proof.
move=> hC hA hx eps he.
pose p := federer1959_nearest_point A.
pose d := mdist x (p x).
have hNear (y:E) (hy:federer1959_unp A y) := federer1959_nearest_point_specification hy.
have hd (y:E) (hy:federer1959_unp A y) :
    fine (federer1959_distance A y) = mdist y (p y).
  have heq := (@federer1959_distance_nearest R n A y (p y)
    (inner_nearest_member_law (hNear y hy).1)).2 (hNear y hy).1.
  by rewrite heq.
have hBound (y:E) (hy:federer1959_unp A y) : mdist x (p y)<=d+2*mdist x y.
  have hL := @federer1959_4_8_1_distance_lipschitz R n A hC hA y x.
  rewrite (hd y hy) (hd x hx) -/d in hL.
  have hB := le_trans (ler_norm (mdist y (p y)-d)) hL.
  change (is_true (mdist y (p y)-d <= mdist y x)) in hB.
  rewrite (metric_sym y x) in hB.
  have hT := metric_triangle x y (p y).
  lra.
apply: contrapT=> hFail.
have hBad (delta : R) (hDelta:0<delta) :
    exists y : E, federer1959_unp A y /\ mdist x y<delta /\ eps<=mdist (p x) (p y).
  apply: contrapT=> hNo; apply: hFail.
  exists delta; split=> // y hy hxy.
  apply: contrapT=> hy'; apply: hNo.
  exists y; split=> //; split=> //.
  by rewrite leNgt; apply/negP.
have [y hy] := choice (fun k : nat=>hBad (k.+1%:R:R)^-1 (ltac:(by rewrite invr_gt0 ltr0n))).
pose K := A `&` metric_closed_ball x (d+2).
have hKc : closed K := closedI hC (@metric_closed_ball_closed R E x (d+2)).
have hK : compact K.
  apply: (subclosed_compact (B:=metric_closed_ball x (d+2))); first exact: hKc.
  - exact: (@euclidean_closed_metric_ball_compact R n x (d+2)).
  - by move=> y0 [_ hy0].
have hyK j : K (p (y j)).
  have [hj [hxj hfar]] := hy j.
  split; first exact (inner_nearest_member_law (hNear _ hj).1).
  change (is_true (mdist x (p (y j))<=d+2)).
  have h1 : (j.+1%:R:R)^-1<=1 by rewrite invf_le1 ?ler1n.
  have h2 := le_trans (ltW hxj) h1.
  have h := hBound _ hj.
  lra.
have [s [b [hs hLim]]] := @compact_metric_sequence_subsequence R E K (fun j=>p (y j)) hK hyK.
have hsGe j : (j <= s j)%N.
  elim: j=> [|j ih]; first by rewrite leq0n.
  have hstep : (j.+1 <= (s j).+1)%N by rewrite ltnS.
  exact: leq_trans hstep (hs j).
have hPF : ProperFilter (\oo : set_system nat) by typeclasses eauto.
have hbA : A b.
  apply: (@closed_cvg nat [the topologicalType of E] \oo hPF (fun j=>p (y (s j))) A hC _ b hLim).
  by exists 0%N=> // j _; exact: (hyK (s j)).1.
have hClose (eps0:R) (hE:0<eps0) :
    exists j, mdist x (y (s j))<eps0 /\ mdist b (p (y (s j)))<eps0.
  have [k hk] := reciprocal_nat_eventually_small hE.
  have hnb : nbhs b [set z | mdist b z < eps0].
    apply: (proj2 (metricType_numDomainType.nbhs_mdistP b _)).
    by exists eps0.
  have hb := hLim _ hnb.
  have [j _ hj] := hb.
  pose i := maxn j k.
  have hij : (j<=i)%N by rewrite /i leq_maxl.
  have hik : (k<=i)%N by rewrite /i leq_maxr.
  exists i; split.
  - exact: lt_trans (hy (s i)).2.1 (hk (s i) (leq_trans hik (hsGe i))).
  - exact: hj i hij.
have hbD : mdist x b<=d.
  apply: contraT; rewrite -ltNge=> hGt.
  pose gap := (mdist x b-d)/4.
  have hGap : 0<gap by rewrite /gap divr_gt0 ?ltr0n ?subr_gt0.
  have [j [hjx hjb]] := hClose gap hGap.
  have hB := hBound _ (hy (s j)).1.
  have hT := metric_triangle x (p (y (s j))) b.
  rewrite (metric_sym (p (y (s j))) b) in hT.
  rewrite /gap in hjx hjb.
  have hFour : (4:R)^-1*4 = 1 by rewrite mulVf ?pnatr_eq0.
  nra.
have hbNear : is_inner_nearest hP x A b.
  split=> // a ha.
  apply: le_trans hbD _.
  change (is_true (N (x-p x) <= N (x-a))).
  exact (inner_nearest_minimal_law (hNear x hx).1 ha).
have hbx : b = p x := (hNear x hx).2 b hbNear.
have [j [_ hjb]] := hClose eps he.
rewrite hbx in hjb.
have hImpossible := le_lt_trans (hy (s j)).2.2 hjb.
by rewrite ltxx in hImpossible.
Qed.

Theorem federer1959_4_8_4_nearest_point_continuous (A : set E) :
  closed A -> A !=set0 -> continuous (fun x : @metric_subset R E (federer1959_unp A) =>
    (federer1959_nearest_point A (val x) : E)).
Proof.
move=> hC hA x U hU.
have [eps he hBall] := proj1 (metricType_numDomainType.nbhs_mdistP (federer1959_nearest_point A (val x) : E) U) hU.
have [r [hr hNear]] := @federer1959_4_8_4_nearest_point_continuous_at A (val x) hC hA (set_valP x) eps he.
apply: (proj2 (metricType_numDomainType.nbhs_mdistP x _)).
exists r=> // y hy; apply: hBall.
exact: hNear _ (set_valP y) hy.
Qed.
End NearestPointContinuity.

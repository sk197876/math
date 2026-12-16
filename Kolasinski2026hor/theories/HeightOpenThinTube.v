(** MK2, Remark 4.9. A nonempty open set cannot be contained in
    the closure of a submanifold of positive codimension. The
    local nearest-point map would have identity differential. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerMetric InnerNearestUP HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormClassOneUP NormDifferentialLocal NormDifferentialLinear NormDifferentialDirectional
  NormBoundedLinearTopology NormClassZeroTopology InnerNormTopologyAdapters CoveringFamilyUP MetricClosedBalls.
From Allard Require Import AllardFiniteTangentProjector.
From Federer1959 Require Import ReachDefinition NearestPointDisplacements NearestPointContinuity.
From MK2 Require Import HeightCurvatureBound HeightNearestProjector HeightNearestIdentity HeightLocalNearest.
From MK2 Require Import HeightUnitNormal.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightOpenThinTube.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation X := (R_n R n).
Local Notation E := (inner_metric_space hP).
Local Notation W := (real_norm_metric_space NX).
Local Notation H := (Hom X X).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation D := (@federer1959_distance R n).
Local Notation reach := (@federer1959_reach R n).
Local Notation ident := (hom_of_linear (linear_id X)).

Lemma mk2_height_distance_zero_closure (M : set E) (x : E) :
  (D M x<=0)%E -> closure M x.
Proof.
move=> hx U hU.
have [r hr hB] := (metricType_numDomainType.nbhs_mdistP x U).1 hU.
have hLt : (D M x<r%:E)%E := le_lt_trans hx (lte_tofin hr).
have [_ [a ha <-] haN] := ereal_inf_lt hLt.
exists a; split=> //.
apply: hB; by move: haN; rewrite lte_fin.
Qed.

Lemma mk2_height_open_not_in_closure (M G : set E) :
  (m<n)%N -> @mk2_4_1_height_setup R n m M ->
  open G -> G !=set0 -> ~ G `<=` closure M.
Proof.
move=> hmn hM hG [z hz] hSub.
have hN := open_nbhs_nbhs (conj hG hz).
have [a [ha haG]] := hSub z hz G hN.
have [r [hr hClose]] := @mk2_height_local_nearest_point R n m M a hM.1 ha.
have [A [Dp [B [d [haA [hU [hClass [hDp _]]]]]]]] :=
  @mk2_4_2_nearest_projector R n m M a hM ha.
pose G0 := A `&` G `&` metric_open_ball a r.
have hAO : open (A : set W) :=
  @norm_class_zero_domain_open R X X N N NX A (npp M) (norm_class_one_zero hClass).
have hBO : open (metric_open_ball a r) := metric_open_ball_open a r.
have hO : open (G0 : set W).
  apply/(inner_norm_openP hP).
  exact: openI (openI ((inner_norm_openP hP A).2 hAO) hG) hBO.
have hA0 : G0 a.
  split; first by split.
  by change (N (a-a)<r); rewrite subrr inner_norm0.
have hI : norm_domain_interior N G0 a :=
  (norm_domain_interior_neighbourhood NX G0 a).2 (open_nbhs_nbhs (conj hO hA0)).
have hId z0 (hz0 : G0 z0) : npp M z0=z0.
  have hB : N (z0-a)<r.
    move: hz0.2; change (N (a-z0)<r -> N (z0-a)<r).
    by rewrite (real_seminorm_subtract NX.1).
  have [_ [_ hEq]] := hClose z0 hB.
  rewrite hEq; exact: mk2_height_nearest_at_member (hSub z0 hz0.1.2).
have hD := norm_differential_restrict (fun x (hx : G0 x)=>hx.1.1) hI
  (norm_class_one_differential hClass haA).
have hD1 := norm_differential_domain_agreement NX hId hD.
have hL : norm_bounded_linear N N ident.
  by exists 1; split; [exact: ler01|move=> x; rewrite hom_of_linearE mul1r].
have hD2 := @norm_differential_linear R X X N N NX NX G0 a ident hI hL.
have hEq := @norm_differential_unique R X X N N NX NX G0 (fun x=>x) a (Dp a) ident hD1 hD2.
have hRank := mk2_height_tangent_projector_not_identity hmn hM.1 ha.
by rewrite -hDp hEq eqxx in hRank.
Qed.

Lemma mk2_height_reach_nonnegative (M : set E) : (0<=reach M)%E.
Proof.
apply: le_ereal_inf_tmp=> _ [a ha <-].
apply: ereal_sup_ubound; exists (0:R)=> //=.
move=> x; rewrite ballEmdist.
move=> h; change (is_true (mdist (a:E) (x:E)<0)) in h.
by move: (le_lt_trans (mdist_ge0 (a:E) (x:E)) h); rewrite ltxx.
Qed.

Lemma mk2_height_positive_reach_of_half_tube (M G : set E) :
  (m<n)%N -> @mk2_4_1_height_setup R n m M ->
  open G -> G !=set0 ->
  (forall z, G z -> (D M z<=(1/2:R)%:E*reach M)%E) ->
  (0<reach M)%E.
Proof.
move=> hmn hM hG hNon hBound.
rewrite lt_neqAle mk2_height_reach_nonnegative andbT eq_sym.
apply/eqP=> hR.
apply: (mk2_height_open_not_in_closure hmn hM hG hNon).
move=> z hz; apply: mk2_height_distance_zero_closure.
by move: (hBound z hz); rewrite hR mule0.
Qed.
End HeightOpenThinTube.

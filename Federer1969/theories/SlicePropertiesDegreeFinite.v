(** Federer (1969), 4.3.2 (6), pp. 438-439: "If g : R^n -> R^n is
    locally Lipschitzian, then <T,g o f,z> = sum_(y in g^-1{z})
    sign[det Dg(y)] <T,f,y> for L^n almost all z."

    Supporting lemmas for the passage from the test-form version
    federer_4_3_2_6_test_form (SlicePropertiesDegreeLocal.v; the null set
    depends on psi) to the identity of currents with one null set
    (federer_4_3_2_6, SlicePropertiesDegreeCurrents.v).  Federer's proof
    (p. 439) ends with the integral identity on Borel sets E; the
    passage to currents is left to the reader.  Recorded proof details:
    - F_(k,K)(U) is a vector space (4.1.12, p. 368), so finite linear
      combinations of members are members (slice_degree_flat_sum);
    - a member of F_(k,K)(U) that vanishes on an F_K dense set C of test
      forms (4.3.1, p. 437) is zero, by |Z(phi)| <= F_K(Z) F_K(phi)
      (4.1.12, p. 367; slice_degree_dense_zero);
    - for every r >= 0 and L^n almost all z, g^-1{z} cap B(0,r) is
      finite: g agrees on B(0,r) with a Lipschitzian map, whose
      multiplicity on the compact set B(0,r) is finite almost
      everywhere (3.2.20, p. 257, from the area formula 3.2.3;
      slice_degree_fibre_finite);
    - for L^n almost all z, <T,f,y> belongs to F_(k,K)(U) for every
      y in g^-1{z} cap B(0,r): (4) gives an L^n null exceptional set
      of y, whose image under the Lipschitzian replacement of g is L^n
      null (2.10.11, p. 176; slice_degree_fibre_flat). *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentDomain CurrentSpaces CurrentPointEvaluation
  FlatCurrentsUP FlatCurrentFinite SmoothCompactSet SmoothTestSpaces
  CurrentEvaluation CurrentFlatNorm CurrentFlatFormSeminormLaws
  CurrentFlatDualSeminormBasic EuclideanLebesgueDimensions HausdorffMeasure
  MetricClosedBalls EuclideanClosedBallCompact LipschitzUP LipschitzBasic
  LipschitzConstantSealed OpenLocalLipschitzCompact MeasureUP MeasureAlmostUP
  MeasureAlmostBasic NumericalSum NumericalSumValues NumericalSumFiniteSupport
  CountingMeasure MappingMultiplicity EuclideanCompactMultiplicity
  MapSliceDefinition SlicePropertiesFlat SlicePropertiesImageSlice
  SlicePropertiesDegreeDensity SlicePropertiesDegreeLipschitz
  SlicePropertiesDegreeLocal.
From mathcomp Require Import lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceDegreeFinite.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation YI:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation Flat K:=(@current_flat_test_seminorm R h2 N k U hU K).
Local Notation FK K T:=(@current_flat_norm R h2 N k U hU K T).

(** Source for [slice_degree_flat_sum]: F_(k,K)(U) is a vector space
    (Federer 4.1.12, p. 368), so W - sum_(y in s) a(y) Z(y) belongs to
    it when W and the Z(y) do; used for the finite fibre sums of
    4.3.2 (6), p. 438.  Supporting lemma (a recorded proof detail). *)
Lemma slice_degree_flat_sum (K:smooth_compact_set hNX U) (s:seq Y)
    (a:Y->R) (Z:Y->C k) (W:C k):
  FlatK k K W->(forall y,y \in s->FlatK k K (Z y))->
  FlatK k K (W-\sum_(y <- s) a y*:Z y).
Proof.
move=>hW;elim:s=>[|x s IH] hs;first by rewrite big_nil subr0.
rewrite big_cons opprD addrA addrAC.
have->:W-\sum_(y <- s) a y*:Z y-a x*:Z x=
    1*:(W-\sum_(y <- s) a y*:Z y)-a x*:Z x by rewrite scale1r.
apply:slice_flat_member_combination.
  by apply:IH=>y hy;apply:hs;rewrite in_cons hy orbT.
by apply:slice_flat_member_scale;apply:hs;rewrite in_cons eqxx.
Qed.

(** Source for [slice_degree_dense_zero]: |Z(phi)| <= F_K(Z) F_K(phi)
    (Federer 4.1.12, p. 367) and the F_K dense countable set C of test
    forms (4.3.1, p. 437): a member of F_(k,K)(U) vanishing on C is 0.
    Used to pass from test forms to currents in 4.3.2 (6), p. 438.
    Supporting lemma (a recorded proof detail). *)
Lemma slice_degree_dense_zero (K:smooth_compact_set hNX U)
    (C0:set (DT k)) (Z:C k):
  (forall (psi:DT k) (eps:R),0<eps->exists chi,C0 chi /\
    Flat K (psi-chi)<eps)->
  FlatK k K Z->(forall chi,C0 chi->value k Z chi=0)->Z=0.
Proof.
move=>hC hZ h0.
have hfin:=flat_current_supported_finite hZ.
have hnn:(0<=FK K Z)%E:=current_flat_dual_nonnegative K (value k Z).
pose c:=fine (FK K Z).
have hc:FK K Z=c%:E by rewrite /c fineK// ge0_fin_numE.
have hc0:0<=c by rewrite -lee_fin -hc.
have hb:=current_flat_dual_finite_bound hc.
apply:current_values_extensional=>psi.
have->:value k 0 psi=0 by rewrite -current_point_evaluation_values linear0.
apply/eqP;rewrite -normr_le0;apply/ler_addgt0Pr=>e he;rewrite add0r.
have hc1:0<c+1 by lra.
have[chi [hchi hd]]:=hC psi (e/(c+1)) (divr_gt0 he hc1).
have->:value k Z psi=value k Z (psi-chi).
  by rewrite linearB /= (h0 chi hchi) subr0.
apply:(le_trans (hb _));apply:(le_trans (ler_wpM2l hc0 (ltW hd))).
rewrite mulrA ler_pdivrMr//;nra.
Qed.

(** Source for [slice_degree_sum_value]: evaluation of a finite sum of
    currents (Federer 4.1.7, p. 356) compared with the numerical sum
    (2.1.1) over a set A outside a finite set F of which the summands
    vanish; used to read 4.3.2 (6), p. 438, on a test form.
    Supporting lemma (a recorded proof detail). *)
Lemma slice_degree_sum_value (G:C k) (F:{fset Y}) (a:Y->R) (Z:Y->C k)
    (A:set Y) (v:Y->\bar R) (chi:DT k):
  (forall y,y \in F->A y)->(forall y,A y->y \notin F->Z y=0)->
  (forall y,A y->v y=(a y*value k (Z y) chi)%:E)->
  numerical_sum A v=Some (value k G chi)%:E->
  value k (G-\sum_(y <- F) a y*:Z y) chi=0.
Proof.
move=>hF hOff hv hSum.
rewrite (numerical_sum_ext hv) (@numerical_sum_real_finite_support R Y A F
  (fun y=>a y*value k (Z y) chi) hF) in hSum; last first.
  move=>y hy hyF;rewrite hOff//.
  by rewrite -current_point_evaluation_values linear0 mulr0.
move:hSum=>[hS].
have hv0 s:value k (\sum_(y <- s) a y*:Z y) chi=
    \sum_(y <- s) a y*value k (Z y) chi.
  elim:s=>[|x s IH].
    by rewrite !big_nil -current_point_evaluation_values linear0.
  rewrite !big_cons -IH -current_value_scale.
  by rewrite -!current_point_evaluation_values linearD.
have e1 (W S:C k):value k (W-S) chi=value k W chi-value k S chi.
  by rewrite -!current_point_evaluation_values linearB.
by rewrite e1 hv0 hS subrr.
Qed.

Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Variable g:Y->Y.
Hypothesis hgLoc:@is_locally_metric_lipschitz R YT YT setT g.
Local Notation sliceF T hT y:=
  (@map_slice R h2 N n k U hU f hLocal T hT y).

(** Source for [slice_degree_fibre_finite]: for L^n almost all z the
    set g^-1{z} cap B(0,r) is finite, so that the sum over g^-1{z} in
    Federer 4.3.2 (6), p. 438, has finitely many nonzero terms; from
    3.2.20, p. 257 (finite multiplicity of a Lipschitzian map on a
    compact set, by the area formula 3.2.3) applied to the Lipschitzian
    map agreeing with g on B(0,r).  Supporting lemma (a recorded proof
    detail). *)
Lemma slice_degree_fibre_finite (r:R):0<=r->measure_almost_everywhere Leb
  [set z|finite_set [set y|NY y<=r /\ g y=z]].
Proof.
move=>hr.
have[gL [hgL hgLg]]:=slice_degree_ball_lipschitz hgLoc hr.
have hB:compact (metric_closed_ball (0:YI) r):=
  @euclidean_closed_metric_ball_compact R n 0 r.
have h:=euclidean_compact_multiplicity_finite hgL hB.
rewrite (slice_degree_hausdorff_lebesgue R n) in h.
apply:(measure_almost_everywhere_mono hLeb _ h)=>z hz /=.
have hfin:finite_set (mapping_fibre gL (metric_closed_ball (0:YI) r) z).
  apply:contrapT=>hInf;move:hz.
  by rewrite /= /mapping_multiplicity counting_measure_infinite.
suff->:[set y|NY y<=r /\ g y=z]=
  mapping_fibre gL (metric_closed_ball (0:YI) r) z by [].
apply/seteqP;split=>y [h1 h3].
  by split;[apply/slice_degree_closed_ball_norm|rewrite hgLg].
have h4:NY y<=r by apply/slice_degree_closed_ball_norm.
by split=>//;rewrite -hgLg.
Qed.

(** Source for [slice_degree_fibre_flat]: "<T,f,y> in F_(m-n,K)(U) for
    L^n almost all y", Federer 4.3.2 (4), p. 438, transported to the
    fibres g^-1{z} cap B(0,r): the L^n null exceptional set of (4) has
    an L^n null image under the Lipschitzian map agreeing with g on
    B(0,r) (2.10.11, p. 176).  Used for 4.3.2 (6).  Supporting lemma
    (a recorded proof detail). *)
Lemma slice_degree_fibre_flat (K:smooth_compact_set hNX U) (T:C (k+n))
    (hTK:FlatK (k+n) K T) (hT:flat (k+n) T) (r:R):0<=r->
  measure_almost_everywhere Leb
    [set z|forall y,NY y<=r->g y=z->FlatK k K (sliceF T hT y)].
Proof.
move=>hr.
have hLf:=LipschitzConstant.laws
  (@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U f
    (smooth_compact_carrier K) hU hLocal (smooth_compact_is_compact K)
    (smooth_compact_in_domain K)).
have h4:=@federer_4_3_2_4 R h2 N n U hU f hLocal K _ hLf k T hTK hT.
have[gL [hgL hgLg]]:=slice_degree_ball_lipschitz hgLoc hr.
pose Z0:=~` [set y|FlatK k K (sliceF T hT y)].
have hZ0:Leb Z0=0.
  by apply:(measure_null_subset hLeb _ h4)=>y hy [_ hy'];exact:hy hy'.
have hN:=slice_degree_null_image hgL hZ0.
apply:(measure_null_subset hLeb _ hN)=>z hz.
apply:contrapT=>hNot;apply:hz=>y hy hgy.
apply:contrapT=>hNF;apply:hNot;exists y=>//.
by rewrite hgLg.
Qed.

End SliceDegreeFinite.

(** Federer (1969), 4.3.2 (6), pp. 438-439: "If g : R^n -> R^n is
    locally Lipschitzian, then <T,g o f,z> = sum_(y in g^-1{z})
    sign[det Dg(y)] <T,f,y> for L^n almost all z."

    This file removes the global Lipschitz condition of
    SlicePropertiesDegreeLipschitz.v and proves (6) on each test form
    psi (federer_4_3_2_6_test_form).

    Recorded proof details (Federer applies 4.1.25, stated in the
    library for Lipschitzian maps, to the locally Lipschitzian g):
    - f(spt T) lies in a closed ball B(0,M) (spt T c K compact, 4.1.12);
      g o P, with P the nearest point retraction of R^n onto B(0,M+1)
      (1.7.13), is Lipschitzian and agrees with g on B(0,M+1)
      (slice_degree_ball_lipschitz);
    - slices for maps agreeing on spt T coincide, because the push
      forwards of T restricted psi coincide (4.1.15;
      slice_degree_slice_agreement);
    - <T,f,y> = 0 unless y in f(spt T), by spt <T,f,y> c f^-1{y} cap
      spt T (4.3.1, p. 437; slice_degree_slice_off_image);
    - for L^n almost all z, g is differentiable at every point of
      g^-1{z}: on B(0,j) the map g agrees with a Lipschitzian map whose
      points of non-differentiability have an L^n null image (4.1.25,
      current_area_undefined_summand_image_null), for j = 1, 2, ...
      (slice_degree_fibre_differentiable).
    Divergence (quantifier order): (6) is proved for each test form
    psi separately, i.e. "for every psi, for L^n almost all z" instead
    of Federer's "for L^n almost all z, as currents"; see PROGRESS.md
    (Agent F19). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormDifferentialLocalAgreement InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading ExteriorDeterminant AlternatingForms AlternatingPairing
  CurrentDomain CurrentSpaces CurrentPointEvaluation FlatCurrentsUP
  FlatCurrentFinite SmoothCompactSet SmoothTestSpaces CurrentContraction
  CurrentContractionSupport CurrentSupportExtensionality
  EuclideanLebesgueDimensions HausdorffMeasure HomeomorphismUP
  InnerOwnNormTopology MetricClosedBalls EuclideanClosedBallCompact
  EuclideanClosedBallRetraction NormCompactFunctionBound
  OpenLocalLipschitzCompact LipschitzUP LipschitzBasic
  MetricLocalLipschitzComposition CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzSupportAgreement MeasureUP MeasureAlmostUP
  MeasureAlmostBasic NumericalSum NumericalSumValues NumericalSumZeroOffSet
  EuclideanLinearMaps PartialFunctionUP CurrentAreaNormalisedImageUP
  CurrentAreaNormalisedImageSealed CurrentAreaGoodFibres MapSliceImage
  MapSliceDefinition MapSliceSliceLaws SlicePropertiesDegreeDensity
  SlicePropertiesDegreeLipschitz.
From mathcomp Require Import lra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceDegreeLocal.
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
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation support d:=(@current_support R h2 N U hU d).
Local Notation loc h:=(@is_locally_metric_lipschitz R XT YT U h).
Local Notation image h hh T hT psi:=
  (@map_slice_image R h2 N n k U hU h hh T hT psi).
Local Notation slice h hh T hT y:=(@map_slice R h2 N n k U hU h hh T hT y).
Local Notation quot h hh T hT y r:=
  (@map_slice_ball_quotient R h2 N n k U hU h hh T hT y r).

(** Source for [slice_degree_image_agreement]: maps agreeing on spt T
    have the same push forward of T restricted psi (4.1.15, p. 372),
    used for the locally Lipschitzian g of Federer 4.3.2 (6), p. 438.
    Supporting lemma (a recorded proof detail). *)
Lemma slice_degree_image_agreement (f1 f2:X->Y) (h1:loc f1) (h3:loc f2)
    (T:C (k+n)) (hT:flat (k+n) T) (psi:DT k):
  (forall x,support (k+n) T x->f1 x=f2 x)->
  image f1 h1 T hT psi=image f2 h3 T hT psi.
Proof.
move=>hA;rewrite /map_slice_image.
apply:(@current_flat_lipschitz_support_agreement R h2 N n n U Full hU hFull
  f1 f2 (fun _ _=>Logic.I) (fun _ _=>Logic.I) h1 h3)=>x hx.
apply:hA;exact:(@current_contraction_support_subset R h2 N k n U hU _ T x hx).
Qed.

(** Source for [slice_degree_slice_agreement]: slices with respect to
    maps agreeing on spt T coincide (4.3.1, p. 437, with 4.1.15), used
    for the locally Lipschitzian g of Federer 4.3.2 (6), p. 438.
    Supporting lemma (a recorded proof detail). *)
Lemma slice_degree_slice_agreement (f1 f2:X->Y) (h1:loc f1) (h3:loc f2)
    (T:C (k+n)) (hT:flat (k+n) T):
  (forall x,support (k+n) T x->f1 x=f2 x)->
  forall z,slice f1 h1 T hT z=slice f2 h3 T hT z.
Proof.
move=>hA z;rewrite /map_slice;congr (xget 0 _).
have hF psi:(fun r=>value k (quot f1 h1 T hT z r) psi)=
    (fun r=>value k (quot f2 h3 T hT z r) psi).
  apply:funext=>r;rewrite !map_slice_ball_quotient_value /map_slice_functional.
  by rewrite (slice_degree_image_agreement h1 h3 hT psi hA).
apply:funext=>Z;rewrite /is_map_slice_at;apply:propext.
by split=>hZ psi;[rewrite -hF|rewrite hF];exact:hZ psi.
Qed.

Variable f:X->Y.
Hypothesis hLocal:loc f.

(** Source for [slice_degree_slice_off_image]: "spt <T,f,y> c f^-1{y}
    cap spt T", Federer 4.3.1, p. 437, hence <T,f,y> = 0 unless y in
    f(spt T); used for the fibre sums of 4.3.2 (6), p. 438.
    Supporting lemma. *)
Lemma slice_degree_slice_off_image (T:C (k+n)) (hT:flat (k+n) T) (y:Y):
  (forall x,support (k+n) T x->f x<>y)->slice f hLocal T hT y=0.
Proof.
move=>hOff.
case:(pselect (exists Z,@is_map_slice_at R h2 N n k U hU f hLocal T hT y Z))
  =>[[Z hZ]|hNo].
  rewrite (map_slice_at_eq hZ).
  apply/(@current_empty_support_iff_zero R h2 N k U hU)=>x hx.
  have[hfx hTx]:=
    @federer_4_3_1_slice_support R h2 N n U hU f hLocal k T hT y Z hZ x hx.
  exact:(hOff x hTx hfx).
by rewrite /map_slice xgetPN// =>Z hZ;apply:hNo;exists Z.
Qed.

Variable g:Y->Y.
Hypothesis hgLoc:@is_locally_metric_lipschitz R YT YT setT g.
Local Notation gf:=(fun x:X=>g (f x)).
Local Notation hgf:=(@metric_local_lipschitz_composition R XT YT YT U Full
  f g (fun _ _=>Logic.I) hLocal hgLoc).

(** Source for [slice_degree_closed_ball_norm]: B(0,r) = {y : |y| <= r}
    in R^n, used in the proof of Federer 4.3.2 (6), p. 439.
    Supporting lemma. *)
Lemma slice_degree_closed_ball_norm (r:R) (y:Y):
  metric_closed_ball (0:YI) r y<->NY y<=r.
Proof.
rewrite /metric_closed_ball /= inner_metric_distanceE sub0r.
by rewrite (real_seminorm_negate hNY.1).
Qed.

(** Source for [slice_degree_ball_lipschitz]: a locally Lipschitzian
    g agrees on B(0,r) with the Lipschitzian map g o P, P the nearest
    point retraction onto B(0,r) (1.7.13, p. 37, and 2.2.7, p. 64);
    this reduces 4.1.25 to Lipschitzian maps in the proof of Federer
    4.3.2 (6), p. 439.  Supporting lemma (a recorded proof detail). *)
Lemma slice_degree_ball_lipschitz (r:R):0<=r->exists gL:Y->Y,
  @is_metric_lipschitz R YI YI setT gL /\ forall y,NY y<=r->gL y=g y.
Proof.
move=>hr.
have[P [hPB [hPid hP1]]]:=@euclidean_closed_ball_retraction_exists R n 0 r hr.
have hB:compact (metric_closed_ball (0:YI) r):=
  @euclidean_closed_metric_ball_compact R n 0 r.
have hc:=homeomorphism_continuous
  (inner_own_norm_homeomorphism (@euclidean_inner_productP R n)).
have hB':@compact YT (metric_closed_ball (0:YI) r).
  have h:=@continuous_compact YI YT (fun x=>x) _ (continuous_subspaceT hc) hB.
  by rewrite image_id in h.
have[L [hL [_ hLB]]]:=@norm_open_local_lipschitz_compact R Y Y NY NY hNY hNY
  setT g (metric_closed_ball (0:YI) r) (fun y _=>norm_full_domain_interior NY y)
  hgLoc hB' (fun _ _=>Logic.I).
exists (fun y=>g (P y));split.
  exists L;split=>//;split;first exact:ltW.
  move=>x y _ _;apply:(le_trans (hLB (P x) (P y) (hPB x) (hPB y))).
  have h1:=hP1.2 x y Logic.I Logic.I;rewrite mul1r in h1.
  exact:(ler_wpM2l (ltW hL) h1).
by move=>y hy;rewrite hPid//;exact/slice_degree_closed_ball_norm.
Qed.

(** Source for [slice_degree_fibre_differentiable]: for L^n almost
    all z, g is differentiable at every point of g^-1{z}, so that
    sign[det Dg(y)] is defined on the whole fibre in Federer 4.3.2 (6),
    p. 438; from 4.1.25, p. 383 (the summand is undefined only on a set
    with L^n null image) applied on the balls B(0,j).  Supporting
    lemma (a recorded proof detail). *)
Lemma slice_degree_fibre_differentiable:measure_almost_everywhere Leb
  [set z|forall y,g y=z->
    exists D:Hom Y Y,has_norm_differential NY NY Full g y D].
Proof.
have hEx (j:nat):exists G:Y->Y,@is_metric_lipschitz R YI YI setT G /\
    forall y,NY y<=j%:R->G y=g y.
  exact:slice_degree_ball_lipschitz.
have[G hG]:=choice hEx.
pose u j:=@CurrentAreaNormalisedImage.value R n n (G j) (fun _=>0).
pose Nj j:=G j @` (~` partial_function_domain (u j)).
have hNull:Leb (\bigcup_(j in setT) Nj j)=0.
  apply:(measure_null_countable_union hLeb (countableP _))=>j _.
  rewrite -slice_degree_hausdorff_lebesgue.
  exact:(@current_area_undefined_summand_image_null R n n (G j) _ (hG j).1).
apply:(measure_null_subset hLeb _ hNull)=>z hz.
apply:contrapT=>hNot;apply:hz=>y hy.
have hy0:0<=NY y:=real_seminorm_nonnegative hNY.1 y.
pose j:=Num.bound (NY y);have hj:NY y<j%:R:=archi_boundP hy0.
have hDom:partial_function_domain (u j) y.
  apply:contrapT=>hNo;apply:hNot;exists j=>//;exists y=>//.
  by rewrite (hG j).2 ?ltW.
have[uv huv]:=hDom.
have[D [hD _]]:=
  (@CurrentAreaNormalisedImage.laws R n n (G j) (fun _=>0) y uv).1 huv.
exists D.
apply:(@norm_differential_local_agreement R Y Y NY NY hNY Full Full (G j) g
  y D (j%:R-NY y))=>//;first by rewrite subr_gt0.
move=>h hh _;apply:(hG j).2.
have:=real_seminorm_triangle hNY.1 y h;lra.
Qed.

Local Notation sliceF T hT y:=(slice f hLocal T hT y).
Local Notation sliceG T hT z:=(slice gf hgf T hT z).

(** Source for [federer_4_3_2_6_test_form]: "If g : R^n -> R^n is
    locally Lipschitzian, then <T,g o f,z> = sum_(y in g^-1{z})
    sign[det Dg(y)] <T,f,y> for L^n almost all z", Federer 4.3.2 (6),
    pp. 438-439, evaluated on each test form psi: for L^n almost all
    z, g is differentiable at every y in g^-1{z} and the numerical sum
    (2.1.1) over g^-1{z} of sign[det Dg(y)] <T,f,y>(psi) is
    <T,g o f,z>(psi).  Divergence: the null set depends on psi. *)
Theorem federer_4_3_2_6_test_form (T:C (k+n)) (hT:flat (k+n) T)
    (psi:DT k):
  measure_almost_everywhere Leb [set z|exists v:Y->\bar R,
    (forall y,g y=z->exists D:Hom Y Y,has_norm_differential NY NY Full g y D /\
      v y=(Num.sg (@euclidean_det R n (hom_as_linear D))*
        value k (sliceF T hT y) psi)%:E) /\
    numerical_sum [set y|g y=z] v=Some (value k (sliceG T hT z) psi)%:E].
Proof.
have[K hK]:=hT.
have hSpt:=@flat_current_supported_support R h2 N (k+n) U hU K T hK.
have[M [hM hBound]]:=@norm_class_zero_compact_bounded R X Y NX NY hNX hNY U
  (smooth_compact_carrier K) f (smooth_compact_is_compact K)
  (smooth_compact_in_domain K)
  (@norm_open_local_lipschitz_class_zero R X Y NX NY hNX hNY U f hU hLocal).
pose r:=M+1.
have[gL [hgL hgLg]]:=
  slice_degree_ball_lipschitz (ltW (ltr_wpDl (ltW hM) ltr01)).
have hFK x:support (k+n) T x->NY (f x)<=M.
  by move=>hx;exact:hBound x (hSpt x hx).
have hSlice z:sliceG T hT z=slice (fun x=>gL (f x))
    (@metric_local_lipschitz_composition R XT YT YT U Full f gL
      (fun _ _=>Logic.I) hLocal
      (@metric_lipschitz_is_local R YT YT setT gL hgL))
    T hT z.
  apply:slice_degree_slice_agreement=>x hx;rewrite hgLg//.
  by have:=hFK x hx;rewrite /r;lra.
have hOff y:r<=NY y->value k (sliceF T hT y) psi=0.
  move=>hy;rewrite (slice_degree_slice_off_image hT).
    by rewrite -current_point_evaluation_values linear0.
  by move=>x hx hfx;have:=hFK x hx;rewrite hfx;move:hy;rewrite /r;lra.
have hL:=@slice_degree_lipschitz_value R h2 N n k U hU f hLocal gL hgL T hT psi.
apply:(measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hL slice_degree_fibre_differentiable)).
move=>z [[v [hOn hSum]] hDiff].
exists (fun y=>if NY y<r then v y else 0%E);split.
  move=>y hy;case:ifPn=>hyr.
    have hgy:gL y=z by rewrite hgLg ?ltW.
    have[D [hDL hv]]:=hOn y hgy;exists D;split=>//.
    apply:(@norm_differential_local_agreement R Y Y NY NY hNY Full Full gL g
      y D (r-NY y))=>//;first by rewrite subr_gt0.
    move=>h hh _;apply:hgLg.
    move:hh;rewrite /r;have:=real_seminorm_triangle hNY.1 y h;lra.
  have[D hD]:=hDiff y hy;exists D;split=>//.
  by rewrite hOff ?mulr0// leNgt.
rewrite (numerical_sum_zero_off_set (A:=[set y|NY y<r])); last first.
  by move=>y _ /negP/negbTE->.
have->:[set y|g y=z] `&` [set y|NY y<r]=[set y|gL y=z] `&` [set y|NY y<r].
  apply/seteqP;split=>y [hy1 hy2];(split;last exact:hy2).
    by rewrite /= hgLg// ltW.
  by rewrite /= -hgLg// ltW.
rewrite (@numerical_sum_ext _ _ _ _ v); last by move=>y [_ /= ->].
rewrite -numerical_sum_zero_off_set ?hSum ?hSlice// =>y hy hyr.
have[D [_ hv]]:=hOn y hy;rewrite hv hOff ?mulr0//.
by rewrite leNgt;apply/negP.
Qed.

End SliceDegreeLocal.

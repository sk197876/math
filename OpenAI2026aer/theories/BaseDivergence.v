(** OpenAI (2026), Lemma 2.2, blueprint lt:new-divergence.
    The integral of the divergence of a tangent field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormDifferentialUP
  NormClassOneUP NormRegularity NormRegularityOperations NormDifferentialDirectional
  InnerNorm InnerMetric InnerProductUP InnerProductLaws HomInner
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  FiniteCoordinates TangentConeUP NormCoordinateSystemUP NormMetric
  NormBoundedLinearTopology MeasureUP MeasureSubsetIntegral SummableRealFunctionUP
  HausdorffMeasure NormClassZeroTopology EuclideanSubmanifoldUP
  RealSubsetIntegralGraph MeasureIntegralUP.
From Allard Require Import AllardFiniteTangentProjector.
From MK2 Require Import HeightCurvatureSecondForm.
From OpenAI2026aer Require Import TangentTensor ChartLocal.
From mathcomp Require Import finmap.
From Federer Require Import CompactFiniteCover SubmanifoldCoordinateSystems
  SummableRealArithmetic NormDifferentialScalarProduct NormRegularityBilinear.
From Allard Require Import AllardRadialSmoothLocalisation.
From Federer Require Import NormDifferentialSubtraction LatticeL1ApproximationLaws
  InnerNormTopologyAdapters.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BaseDivergence.
Variables (R : realType) (m n : nat).
Local Notation E := (R_n R m).
Local Notation V := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation GN := (inner_norm_real_norm hA).
Local Notation NV := (inner_norm hB).
Local Notation GV := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hA).
Local Notation Y := (inner_metric_space hB).
Variable S : set Y.
Hypothesis surface : @is_euclidean_submanifold R n m 2 S.
Local Notation IP := (hom_inner hB hB (@coordinate_basisP R n)).
Local Notation tau := (@allard_finite_tangent_projector R n m S).
Local Notation Ha := (@hausdorff_measure R Y m).
Local Notation div := (@aer_base_divergence R m n S).

(** Source for [aer_chart_domain]: blueprint lt:new-divergence,
    first paragraph, and Federer (1969), 3.1.19(4), p. 231. *)
Definition aer_chart_domain (W : set Y) :=
  exists (A : set X) phi psi, is_norm_coordinate_system GV GN S W A phi psi 2%N.

(** Source for [aer_chart_domain_open]: blueprint lt:new-divergence,
    first paragraph. *)
Lemma aer_chart_domain_open W : aer_chart_domain W -> open W.
Proof.
move=> [A [phi [psi chart]]]; apply/(inner_norm_openP hB W).
rewrite openE=> x wx; apply/(norm_domain_interior_neighbourhood GV _ x).
exact: (norm_class_continuous (norm_coordinate_class_forward chart) wx).1.
Qed.

(** Source for [aer_chart_cover]: blueprint lt:new-divergence,
    reduction to a finite number of coordinate neighbourhoods. *)
Lemma aer_chart_cover (K : set Y) :
  compact K -> K `<=` S -> exists s : seq (set Y),
    (forall W, W \in s -> aer_chart_domain W) /\
    K `<=` \bigcup_(W in [set W | W \in s]) W.
Proof.
move=> ck ks.
have cover : K `<=` \bigcup_(W in aer_chart_domain) W.
  move=> y ky; have [W [A [phi [psi [wy chart]]]]] :=
    @submanifold_coordinate_system_exists R n m 2 S surface y (@ks _ ky).
  exists W=> //; by exists A, phi, psi.
have [F good allK] := @compact_open_finite_cover Y (set Y) aer_chart_domain id K
  ck aer_chart_domain_open cover.
exists (enum_fset F); split.
- by move=> W hw; have := good W hw; rewrite in_setE.
by move=> y ky; have [W hw wy] := allK y ky; exists W.
Qed.
(** Source for [aer_divergence_cover]: blueprint lt:new-divergence.
    Split the field by a smooth cutoff equal to one on the part
    of K missed by all but the first chart. *)
Lemma aer_divergence_cover (s : seq (set Y)) :
  (forall W, W \in s -> aer_chart_domain W) ->
  forall (K : set Y) (g : V -> V) (F : V -> Hom V V),
    compact K -> K `<=` S -> K `<=` \bigcup_(W in [set W | W \in s]) W ->
    is_norm_class_one_field NV NV setT g F ->
    (forall y, S y -> norm_tangent_cone NV S y (g y)) ->
    (forall y, S y -> ~ K y -> g y = 0) ->
    is_measure_integral Ha (real_total_integrand (div F)) 0%E.
Proof.
have mh := @hausdorff_measure_is_measure R Y m.
elim: s=> [|W s ih] good K g F ck ks cover field tang off.
- have zero : div F = fun _ => 0.
    apply: funext=> y; apply: (aer_base_divergence_off surface ck field off).
    move=> ky; have [W hw wy] := cover y ky; by move: hw.
  rewrite zero; exact: real_total_zero_integral mh.
have gs U (hu : U \in s) : aer_chart_domain U.
  by apply: good; rewrite in_cons hu orbT.
have cw : aer_chart_domain W by apply: good; rewrite in_cons eqxx.
pose O := \bigcup_(U in [set U | U \in s]) U.
have oo : open O by apply: bigcup_open=> U hu; exact: aer_chart_domain_open (gs U hu).
pose C := K `&` ~` O.
have cc : compact C := compact_closedI ck (open_closedC oo).
have sub : C `<=` W.
  move=> y [ky miss]; have [U hu uy] := cover y ky.
  move: hu; rewrite /= in_cons; case/orP=> [/eqP <-|hu] //.
  by exfalso; apply: miss; exists U.
have [chi [dchi [H [L [M [[oh [ch one]] [cl [lw cut]] _ [smooth _] _]]]]]] :=
  @allard_radial_smooth_localisation R n W C (aer_chart_domain_open cw) cc sub.
pose u y := chi y *: g y.
have cg := (@norm_class_firstP R V V NV NV GV GV setT g).2 (ex_intro _ F field).
have cu : norm_class GV GV setT u 1%N :=
  @norm_class_scalar_product R V V NV NV GV GV setT chi g 1 (smooth 1%N) cg.
have [D du] := (@norm_class_firstP R V V NV NV GV GV setT u).1 cu.
have fixed y (sy : S y) := height_projector_fixed surface sy (tang y sy).
have tu y (sy : S y) : norm_tangent_cone NV S y (u y).
  have := @aer_tangent_range R n m S surface y (u y) sy.
  by rewrite /u (linZ (hom_linear _)) (fixed y sy).
have zu y (sy : S y) : ~ (K `&` L) y -> u y = 0.
  move=> out; rewrite /u; case: (pselect (K y))=> ky.
  - have nl : ~ L y by move=> ly; apply: out.
    by rewrite (cut y nl).1 scale0r.
  by rewrite (off y sy ky) scaler0.
have [A [phi [psi chart]]] := cw.
have part := @aer_chart_local_divergence R m n S W A phi psi chart (K `&` L) u D
  surface (compact_closedI ck (compact_closed (@metric_hausdorff R Y) cl))
  (fun y hy => @ks _ hy.1) du tu zu (fun y hy => @lw _ hy.2).
pose v y := g y - u y.
have [E' dv] := (@norm_class_firstP R V V NV NV GV GV setT v).1
  (norm_class_subtract cg cu).
have tv y (sy : S y) : norm_tangent_cone NV S y (v y).
  have := @aer_tangent_range R n m S surface y (v y) sy.
  by rewrite /v (linB (hom_linear _)) (fixed y sy)
    (height_projector_fixed surface sy (tu y sy)).
have zv y (sy : S y) : ~ (K `&` ~` H) y -> v y = 0.
  move=> out; rewrite /v /u; case: (pselect (H y))=> hy.
  - by rewrite (one y hy) scale1r subrr.
  have nk : ~ K y by move=> ky; apply: out.
  by rewrite (off y sy nk) scaler0 subrr.
have rest : K `&` ~` H `<=` O.
  move=> y [ky nh]; case: (pselect (O y))=> // ny; exfalso; apply: nh; exact: (@ch y (conj ky ny)).
have remaining := ih gs _ v E' (compact_closedI ck (open_closedC oh))
  (fun y hy => @ks _ hy.1) rest dv tv zv.
have total := @real_total_integral_add R Y Ha mh _ _ 0 0 part remaining.
have sum : (fun y => div D y + div E' y) = div F.
  apply: funext=> y.
  have eqn : E' y = F y - D y.
    exact: (norm_differential_unique GV GV (norm_class_one_differential dv I)
      (norm_differential_subtract GV GV (norm_class_one_differential field I)
        (norm_class_one_differential du I))).
  rewrite /aer_base_divergence eqn; case: asboolP=> _; last exact: add0r.
  by rewrite (bilBl (inner_bilinear (hom_inner_productP hB hB (@coordinate_basisP R n))))
    addrC subrK.
by rewrite sum add0r in total.
Qed.
Variables (K : set Y) (g : V -> V) (F : V -> Hom V V).
Hypotheses (ck : compact K) (ks : K `<=` S)
  (field : is_norm_class_one_field NV NV setT g F)
  (tang : forall y, S y -> norm_tangent_cone NV S y (g y))
  (off : forall y, S y -> ~ K y -> g y = 0).

(** Source for [aer_base_divergence_integral]: blueprint
    lt:new-divergence, with zero extension from S. *)
Theorem aer_base_divergence_integral :
  is_measure_integral Ha (real_total_integrand (div F)) 0%E.
Proof.
have [s [good cover]] := aer_chart_cover ck ks.
exact: (aer_divergence_cover good ck ks cover field tang off).
Qed.

(** Source for [aer_tangent_divergence_integral]: blueprint
    lt:new-divergence, applied on the submanifold itself. *)
Theorem aer_tangent_divergence_integral :
  is_measure_subset_integral Ha S
    (real_total_integrand (fun y => IP (F y) (tau y))) 0%E.
Proof.
apply: (@real_subset_integral_total R Y Ha S _ (div F) _ _ _).2
  aer_base_divergence_integral.
- by move=> y sy; rewrite /aer_base_divergence (asboolT sy).
by move=> y out; rewrite /aer_base_divergence; case: asboolP.
Qed.
End BaseDivergence.

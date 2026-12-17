(** Federer (1969), 4.3.3, p. 440: the fibre formula for top-degree
    slices follows from 4.3.2(6) applied to the inclusion. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorDeterminant EuclideanLinearMaps
  LipschitzUP LipschitzBasic MetricLocalLipschitzComposition
  CurrentSpaces CurrentDirac FlatCurrentsUP EuclideanLebesgueDimensions
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MapSliceDefinition
  SlicePropertiesDegreeLipschitz SlicePropertiesDegreeLocal
  SlicePropertiesDegreeCurrents.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTopComposition.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).

(** Source for [slice_top_null_image]: supporting transport of the
    Lebesgue-point exceptional set through g in Federer 4.3.3,
    p. 440, by 2.10.11, p. 176, and countable closed-ball exhaustion. *)
Local Lemma slice_top_null_image (g : X -> X) (A : set X) :
  @is_locally_metric_lipschitz R XT XT setT g ->
  Leb A = 0 -> Leb (g @` A) = 0.
Proof.
move=> hg hA.
have hBall (j : nat) : exists G : X -> X,
    @is_metric_lipschitz R XI XI setT G /\
    forall x, N x <= j%:R -> G x = g x.
  have hj : (0 <= j%:R :> R) by exact: ler0n.
  exact: (@slice_degree_ball_lipschitz R n g hg j%:R hj).
have [G hG] := choice hBall.
have hUnion : Leb (\bigcup_(j in setT) (G j @` A)) = 0.
  apply: (measure_null_countable_union hLeb (countableP _))=> j _.
  exact: (@slice_degree_null_image R n (G j) (hG j).1 A hA).
apply: (measure_null_subset hLeb _ hUnion)=> z [x hx <-].
have hNonneg : 0 <= N x := real_seminorm_nonnegative hN.1 x.
pose j := Num.bound (N x).
have hRadius : N x < j%:R := archi_boundP hNonneg.
exists j=> //.
by exists x=> //; rewrite (hG j).2 ?ltW.
Qed.

Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation C d := (@current_space R h2 n U hU d).
Local Notation Flat := (@is_flat_current R h2 n n U hU).
Local Notation Dirac := (@dirac_current R h2 n U hU).
Local Notation Lipschitz := (@is_locally_metric_lipschitz R XT XT).

(** Source for [slice_top_inclusion_lipschitz]: the original inclusion
    of U in Euclidean space in Federer 4.3.3, p. 440, is locally
    Lipschitz. Supporting lemma with no restriction on the dimension. *)
Lemma slice_top_inclusion_lipschitz : Lipschitz U (fun x : X => x).
Proof.
apply: metric_lipschitz_is_local.
apply: (@metric_lipschitz_of_bound R XT XT U (fun x => x) 1).
split; first exact: ler01.
by move=> x y _ _; rewrite mul1r.
Qed.

Local Notation sliceg g hg T hT z :=
  (@map_slice R h2 n n 0 U hU g hg T hT z).

(** Source for [slice_top_composition_of_identity]: the second
    formula of Federer 4.3.3, p. 440, follows from the inclusion
    formula and 4.3.2(6). The finite subset of the fibre contains
    every nonzero weighted point current. Supporting implication. *)
Lemma slice_top_composition_of_identity (T : C n) (hT : Flat T) (r : X -> R)
    (g : X -> X) (hg : Lipschitz setT g) (hgU : Lipschitz U g) :
  measure_almost_everywhere Leb
    [set x | sliceg (fun z => z) slice_top_inclusion_lipschitz T hT x =
      r x *: Dirac x] ->
  measure_almost_everywhere Leb
    [set y | exists (F : {fset X}) (D : X -> Hom X X),
      [/\ forall x, x \in F -> g x = y,
       forall x, g x = y -> has_norm_differential N N setT g x (D x),
       forall x, g x = y -> x \notin F ->
         (Num.sg (@euclidean_det R n (hom_as_linear (D x))) * r x) *: Dirac x = 0 &
       sliceg g hgU T hT y =
         \sum_(x <- F)
           (Num.sg (@euclidean_det R n (hom_as_linear (D x))) * r x) *: Dirac x]].
Proof.
move=> hPoint.
pose Good := [set x | sliceg (fun z => z) slice_top_inclusion_lipschitz T hT x =
  r x *: Dirac x].
have hExceptional : Leb (g @` (~` Good)) = 0.
  exact: slice_top_null_image hg hPoint.
have hGood : measure_almost_everywhere Leb (~` (g @` (~` Good))).
  by rewrite /measure_almost_everywhere setCK.
(* Apply the composition law of Federer 4.3.2(6), p. 438. *)
have hFormula := @federer_4_3_2_6 R h2 n n 0 U hU (fun x => x)
  slice_top_inclusion_lipschitz g hg T hT.
apply: (measure_almost_everywhere_mono hLeb _
  (measure_almost_everywhere_and hLeb hFormula hGood)).
move=> y [[F [D [hF hD hOff hEq]]] hy].
have hId x : g x = y -> sliceg (fun z => z) slice_top_inclusion_lipschitz T hT x =
    r x *: Dirac x.
  move=> hx; change (Good x); apply: contrapT=> hbad.
  by apply: hy; exists x.
exists F, D; split=> //.
- by move=> x hx hxF; rewrite -scalerA -(hId x hx) hOff // scaler0.
- pose hgs := @metric_local_lipschitz_composition R XT XT XT U setT
    (fun x => x) g (fun _ _ => Logic.I) slice_top_inclusion_lipschitz hg.
  transitivity (sliceg (fun z => g z) hgs T hT y).
    exact: (congr1 (fun h => sliceg g h T hT y) (Prop_irrelevance hgU hgs)).
  rewrite /hgs hEq; apply: eq_big_seq=> x hx.
  by rewrite (hId x (hF x hx)) scalerA.
Qed.
End SliceTopComposition.

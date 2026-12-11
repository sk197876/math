(** Federer (1969), 4.2.28, p. 434. The components on the
    smaller ball are genuine analytic blocks with compact
    closure in the defining open set. The sphere equation
    is incorporated in the original nonvanishing factor. *)
From mathcomp Require Import all_boot all_order all_algebra boolp finmap
  cardinality classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  NormBoundedLinearTopology FiniteCoordinates FunctionalAnalyticSubmanifoldUP
  FiniteNormEquivalence
  FunctionalAnalyticContainment EuclideanSubmanifoldComponents
  ConnectedComponentRelativeClosure
  AnalyticSourceTranslation EuclideanSquaredNormAnalytic
  NormAnalyticUP NormAnalyticConstant NormAnalyticOperations
  AnalyticChainBlockCutGeometry AnalyticChainBlockEquations
  AnalyticChainOrientationField.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticLocalBallBlocks.
Variable R : realType.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (@scalar_absolute_value_norm R).
Local Notation Analytic := (@norm_analytic R X R^o NX NS hNX hNS).
Local Notation Presentation := (@is_functional_analytic_presentation R n m).
Local Notation part := (@connected_component XT).
Variable a : X.
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation ball := ([set x : X | NX (x - a) < r]).
Local Notation K := ([set x : X | NX (x - a) <= r]).
(** Source for [analytic_chain_sphere_cut]: the analytic
    sphere equation on the smaller ball in Federer 4.2.28,
    p. 434, taken with positive sign on its interior. *)
Definition analytic_chain_sphere_cut x := r ^+ 2 - (NX (x - a)) ^+ 2.
Local Notation sphere_cut := analytic_chain_sphere_cut.

(** Source for [analytic_chain_sphere_cut_positive]:
    the positive sphere locus is the actual open ball
    used in Federer 4.2.28, p. 434. *)
Lemma analytic_chain_sphere_cut_positive x :
  0 < sphere_cut x <-> ball x.
Proof.
by rewrite /sphere_cut subr_gt0 ltr_sqr ?nnegrE ?inner_norm_nonnegative
  ?(ltW hr).
Qed.

(** Source for [analytic_chain_local_ball_blocks]: the
    connected regular pieces in Federer 4.2.28, p. 434,
    after the sphere is included in the analytic cutoff. *)
Theorem analytic_chain_local_ball_blocks (U S : set X)
    (f : 'I_(n - m) -> X -> R) (g : X -> R) :
  Presentation U S f g -> K `<=` U ->
  let S' := [set x | S x /\ sphere_cut x <> 0] in
  Presentation U S' f (fun x => g x * sphere_cut x) /\
  exists (I : finType) (b : I -> X),
    (forall i, (S `&` ball) (b i)) /\
    (forall i, part S' (b i) = part (S `&` ball) (b i)) /\
    (forall i j x, part S' (b i) x -> part S' (b j) x -> i = j) /\
    (forall i, @compact XT (@closure XT (part S' (b i))) /\
      @closure XT (part S' (b i)) `<=` U /\
      ((S `&` ball) `&` @closure XT (part S' (b i))) `<=` part S' (b i)) /\
    S `&` ball = (\bigcup_i part S' (b i)).
Proof.
move=> hP hKU S'.
have hU := @analytic_block_open_interior R n m U S f g hP.
have hSquare0 := @norm_analytic_source_translation R X R^o NX NS hNX hNS
  (@setT X) (fun x => (NX x)^+2) (-a) (@euclidean_squared_norm_analytic R n).
have hSquare : Analytic U (fun x => (NX (x-a))^+2).
  have e : (fun x => (NX (x-a))^+2) = (fun x => (NX (-a+x))^+2).
    by apply: funext=> x; rewrite addrC.
  rewrite e; apply: (@norm_analytic_open_restriction R X R^o NX NS hNX hNS
    [set x | @setT X (-a + x)] U _ (fun _ _ => Logic.I) hU hSquare0).
have hConst := @norm_constant_analytic R X R^o NX NS hNX hNS U hU (r^+2).
have hSphere : Analytic U sphere_cut := norm_analytic_subtract hConst hSquare.
have hP' := @analytic_block_presentation_nonzero_cut R n m U S f g
  sphere_cut hP hSphere.
split; first exact hP'.
have hS' := (@functional_analytic_presentation_exists R n m U S').2
  (ex_intro _ f (ex_intro _ (fun x => g x * sphere_cut x) hP')).
have hK := @finite_norm_closed_ball_compact R X n (@coordinate_basis R n)
  (@coordinate_basisP R n) NX hNX a r.
have hClosed := @compact_closed XT K (@metric_hausdorff R XT) hK.
have hFin := @analytic_block_compact_component_finiteness
  R n m U S' K hS' hK hKU.
pose B := S `&` ball.
have hBS' : B `<=` S'.
  move=> x [hxS hxR]; split=> // e.
  have hxPos := (analytic_chain_sphere_cut_positive x).2 hxR.
  by rewrite e ltxx in hxPos.
have hBK : B `<=` K by move=> x [_ hx]; exact: ltW hx.
have hCs x : B x -> part S' x `<=` B.
  move=> hx.
  have hC x' : part S' x x' -> S' x' := @connected_component_sub XT S' x x'.
  have hUC x' (hx' : part S' x x') : U x' :=
    (functional_analytic_domain_containment hS') x' (hC x' hx').
  have hPos := @analytic_block_connected_positive_cut R n U (part S' x)
    sphere_cut x hU hSphere (@component_connected XT S' x) hUC
    (@connected_component_refl XT S' x (@hBS' x hx))
    ((analytic_chain_sphere_cut_positive x).2 hx.2)
    (fun y hy => (hC y hy).2).
  move=> y hy; split; first exact: (hC y hy).1.
  exact: (analytic_chain_sphere_cut_positive y).1 (hPos y hy).
have eCs x : B x -> part S' x = part B x.
  move=> hx; apply/seteqP; split.
  - exact: (@connected_component_max XT B (part S' x) x
      (@connected_component_refl XT S' x (@hBS' x hx)) (hCs x hx)
      (@component_connected XT S' x)).
  have hSub : part B x `<=` S'.
    by move=> y hy; apply: hBS'; exact: (@connected_component_sub XT B x y hy).
  exact: (@connected_component_max XT S' (part B x) x
    (@connected_component_refl XT B x hx) hSub (@component_connected XT B x)).
pose F := part S' @` B.
have hF : finite_set F.
  apply: sub_finite_set _ hFin.
  move=> Q [x hx <-]; exists x=> //.
  exact: conj (@hBS' x hx) (@hBK x hx).
have [F' eF] := finite_fsetP.1 hF.
have hCentre (i : F') : exists x, B x /\ val i = part S' x.
  have hi : F (val i) by rewrite eF; exact: valP i.
  by move: hi => [x hx <-]; exists x.
have [b hb] := choice hCentre.
exists (F' : finType), b.
split; first by move=> i; exact: (hb i).1.
split; first by move=> i; exact: eCs (hb i).1.
split.
- move=> i j x hxi hxj; apply: val_inj.
  by rewrite (hb i).2 (hb j).2 (same_connected_component hxi)
    (same_connected_component hxj).
split; last first.
- apply/seteqP; split=> x.
  + move=> hx.
    have hxF : F (part S' x) by exists x.
    have hxF' : part S' x \in F' by move: hxF; rewrite eF.
    pose i : F' := [` hxF']%fset.
    exists i; first exact: Logic.I.
    rewrite -(hb i).2.
    exact: (@connected_component_refl XT S' x (@hBS' x hx)).
  move=> [i _ hi]; exact: (@hCs (b i) (hb i).1 x hi).
move=> i.
have hC := hCs (b i) (hb i).1.
have hClK : @closure XT (part S' (b i)) `<=` K.
  move=> x hx; apply: hClosed.
  apply: (@closureS XT _ K _ x hx).
  by move=> y hy; exact: (@hBK y (@hC y hy)).
split; first exact: (@subclosed_compact XT _ K
  (@closed_closure XT (part S' (b i))) hK hClK).
split; first by move=> x hx; exact: (@hKU x (@hClK x hx)).
rewrite (eCs (b i) (hb i).1).
exact: (@connected_component_relative_closure XT B (b i) (hb i).1).
Qed.
End AnalyticLocalBallBlocks.

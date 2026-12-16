(** Menne (2010), 2.2, p. 374. The affine components are
    unique up to permutation. An affine equality on a nonempty
    open set extends to the whole space. The finitely many
    permutation equality sets cover the space, so one of them
    contains such an open set. *)
From mathcomp Require Import all_boot all_order all_algebra perm boolp
  classical_sets reals topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm InnerNormedTopology EuclideanHomOperator HomSpaceTopology
  Bilinear NormMetricScaleContinuity MetricProductBackground ContinuousEqualizerClosed.
From Menne2010 Require Import MultiplePoints AffineMultiplePoints.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineSheetRepresentation.
Variables (R : realType) (n m Q : nat).
Local Notation X := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R n)].
Local Notation Y := [the metricType R of
  inner_metric_space (@euclidean_inner_productP R m)].
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation L := (Hom (R_n R n) (R_n R m)).

Local Lemma affine_map_continuous (v : Y) (F : L) :
  continuous (fun x : X => (v + F x : Y)).
Proof.
apply: (@metric_fixed_lipschitz_continuous R X Y _
  (euclidean_operator_norm F)); first exact: hom_operator_norm_nonnegative.
move=> x y; rewrite !inner_metric_distanceE -!inner_norm_topologyE.
rewrite opprD addrACA subrr add0r -(linB (hom_linear F)).
exact: hom_operator_norm_bound.
Qed.

Local Lemma affine_equality_on_open_set (U : set X) v w (F G : L) :
  open U -> (exists x, U x) ->
  (forall x, U x -> v + F x = w + G x) ->
  v = w /\ F = G.
Proof.
move=> open_U [z hz] equality.
have near_U : nbhs z U by move: open_U; rewrite openE=> h; exact: h z hz.
have [e positive_e ball_U] :=
  (metricType_numDomainType.nbhs_mdistP z U).1 near_U.
have at_z := equality z hz.
have equal_linear : F = G.
  apply: hom_ext=> x.
  have hx : 0 <= N x := inner_norm_nonnegative _ x.
  pose c := e / (1 + N x).
  have c_den : 0 < 1 + N x by rewrite ltr_pwDl.
  have positive_c : 0 < c by rewrite /c divr_gt0.
  have scale : c * N x < e.
    by rewrite /c mulrAC ltr_pdivrMr // mulrDr mulr1 ltrDr.
  have hUx : U (z + c *: x).
    apply: ball_U.
    change (mdist z (z + c *: x) < e).
    rewrite inner_metric_distanceE -inner_norm_topologyE.
    change (N (z - (z + c *: x)) < e).
    have difference : z - (z + c *: x) = -(c *: x).
      by rewrite opprD addrA subrr add0r.
    by rewrite difference inner_normN inner_normZ ger0_norm ?ltW.
  have E := equality (z + c *: x) hUx.
  rewrite !(linD (hom_linear _)) !(linZ (hom_linear _)) !addrA at_z in E.
  have scaled : c *: F x = c *: G x := addrI (w + G z) E.
  have unscaled := congr1 (fun y : R_n R m => c^-1 *: y) scaled.
  by move: unscaled; rewrite !scalerA mulVf ?gt_eqF // !scale1r.
split; last exact: equal_linear.
by rewrite equal_linear in at_z; exact: (addIr (G z) at_z).
Qed.

Theorem menne_affine_sheet_permutation (a b : 'I_Q -> R_n R m)
    (F G : 'I_Q -> L) :
  (forall x, menne_affine_multiple_point a F x =
    menne_affine_multiple_point b G x) ->
  exists p : 'S_Q, forall i, a i = b (p i) /\ F i = G (p i).
Proof.
move=> models_equal.
pose E (p : 'S_Q) :=
  [set x : X | forall i, a i + F i x = b (p i) + G (p i) x].
have closed_E p : closed (E p).
  have e : E p = \bigcap_i [set x : X | a i + F i x = b (p i) + G (p i) x].
    apply/seteqP; split=> x; first by move=> hx i _; exact: hx.
    by move=> h i; exact: h i Logic.I.
  rewrite e; apply: closed_bigI=> i _.
  refine (@continuous_equalizer_closed X Y
    (fun x : X => (a i + F i x : Y))
    (fun x : X => (b (p i) + G (p i) x : Y))
    (@metric_hausdorff R Y) (@affine_map_continuous (a i) (F i))
    (@affine_map_continuous (b (p i)) (G (p i)))).
apply: contrapT=> no_perm.
have avoid p (U : set X) :
    open U -> (exists x, U x) -> exists x, (U `&` (~` E p)) x.
  move=> open_U nonempty_U.
  apply: contrapT=> none; apply: no_perm; exists p=> i.
  apply: (affine_equality_on_open_set open_U nonempty_U)=> x hx.
  have good : E p x by apply: contrapT=> bad; apply: none; exists x.
  exact: good i.
have avoid_list (ps : seq 'S_Q) (U : set X) :
    open U -> (exists x, U x) ->
    exists x, U x /\ forall p, p \in ps -> ~ E p x.
  elim: ps U=> [|p ps ih] U open_U nonempty_U.
  - have [x hx] := nonempty_U; by exists x; split.
  - have [x [[hx good] good_rest]] :=
      ih (U `&` (~` E p)) (@openI X U (~` E p) open_U (closed_openC (closed_E p)))
        (@avoid p U open_U nonempty_U).
    exists x; split=> // q; rewrite in_cons=> /orP [/eqP ->|in_ps] //.
    exact: good_rest q in_ps.
have nonempty : exists x : X, setT x by exists 0.
have [x [_ no_match]] := avoid_list (enum 'S_Q) setT openT nonempty.
have /menne_qpoint_of_tuple_perm [p perm_p] := models_equal x.
have p_enum : p \in enum 'S_Q by rewrite mem_enum.
apply: (no_match p p_enum).
by move=> i; move: (perm_p i); rewrite !tnth_mktuple.
Qed.

End AffineSheetRepresentation.

(** Federer (1969), 4.3.9 (3), pp. 445–446: use the
    actual affine homotopy and smooth its two endpoints with
    the original Lipschitz bound on the compact set. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  functions classical_sets reals topology lra ring.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP NormRegularity
  NormRegularityOperations NormOpenDomainLaws NormClassZeroTopology InnerNorm InnerNormInequalities
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate
  EuclideanOneNormDifferential EuclideanBlockLinearMaps EuclideanBlockCoordinates
  EuclideanHomOperator EuclideanOperatorConvexBound CoareaPerturbationBound
  HomSpaceTopology SmoothCompactSet LipschitzUP LipschitzBasic
  CurrentHomotopyUP CurrentHomotopyDomain CurrentHomotopyTimeVelocity
  CurrentHomotopySliceDifferential CurrentAffineHomotopySealed CurrentAffineHomotopyClass
  CurrentAffineHomotopyGeometry CurrentAffineHomotopyDifferential CurrentAffineHomotopyUP
  CurrentMapDifferential CurrentCompactTimeCylinder CurrentSmoothApproximationUP
  CurrentLipschitzCompactImage
  CriticalLocalDerivativeBound AdmissibleDeformationTimeProductSmoothing
  AdmissibleDeformationPushforward SliceTimeProducts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceTimeAffineBounds.
Variable R : realType.
Variables N n : nat.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation Z := (R_n R N.+1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R N.+1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R N.+1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Local Notation A := (fun _ : R => True).
Local Notation W := (fun _ : Y => True).
Local Notation hW := (fun (y : Y) (_ : W y) => @norm_full_domain_interior R Y NY y).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation V := (@current_homotopy_product_domain R N A U).
Local Notation Point t x := (@euclidean_block_join R 1 N (@euclidean_one_embed R t,x)).
Local Notation p := (@euclidean_first_block_map R 1 N).
Local Notation q := (@euclidean_last_block_map R 1 N).
Local Notation tcoord z := (@euclidean_one_project R (p z)).
Local Notation v := (@euclidean_first_injection_map R 1 N (@euclidean_one_embed R 1)).
Local Notation E := (@euclidean_last_injection_map R 1 N).
Local Notation H f g := (@CurrentAffineHomotopy.value R N n f g).
Local Notation D f x := (@current_map_differential R N n U f x).
Local Notation DH f g z := (@current_map_differential R N.+1 n V (H f g) z).
Local Notation Op := (@euclidean_operator_norm R N n).
Local Notation OpH := (@euclidean_operator_norm R N.+1 n).

(** Source for [slice_time_affine_partial_bounds]: by the affine
    differentiations of Federer 4.1.9, p. 364, the two
    derivatives needed in 4.3.9 (3), p. 446, are g-f
    and (1-t)Df+tDg. The total derivative cap is the sum
    of the time and spatial bounds, as in the admissible
    approximation of 4.1.14, p. 370. *)
Lemma slice_time_affine_partial_bounds (f g : X -> Y) (L : R)
    (hf : norm_class_all_orders hNX hNY U f)
    (hg : norm_class_all_orders hNX hNY U g)
    (hLf : @is_metric_lipschitz_bound R XT YT U f L)
    (hLg : @is_metric_lipschitz_bound R XT YT U g L)
    (z : Z) :
  (0 <= tcoord z <= 1) -> U (q z) ->
  DH f g z v = g (q z) - f (q z) /\
  Op (hom_comp (DH f g z) E) <= L /\
  OpH (DH f g z) <= NY (g (q z) - f (q z)) + L.
Proof.
move=> ht hx.
pose t := tcoord z.
pose x := q z.
have hz : Point t x = z.
  by rewrite /t /x euclidean_one_projectK; exact: euclidean_block_splitK.
have hDerivativeBound u (hu : norm_class_all_orders hNX hNY U u)
    (hLu : @is_metric_lipschitz_bound R XT YT U u L) : Op (D u x) <= L.
  apply: hom_operator_norm_least; first exact: hLu.1.
  move=> w; change (NY (D u x w) <= L * NX w).
  (* Actual directional quotient bound, Federer 3.1.1 (1), p. 209. *)
  have hD := @current_map_differential_actual R N n U u hu x hx.
  have hMetric y a (hy : U y) (ha : U a) : NY (u y - u a) <= L * NX (y - a).
    exact: (hLu.2 y a hy ha).
  have hInterior : norm_domain_interior NX U x := @hU x hx.
  have hBound := @critical_local_lipschitz_differential_bound R X Y NX NY hNX hNY
    U U u x (D u x) L hD hInterior (@hMetric) w.
  exact hBound.
have hfD := hDerivativeBound f hf hLf.
have hgD := hDerivativeBound g hg hLg.
pose hh := @current_affine_ambient_homotopy R N n U hU f g hf hg.
have hClass : @is_current_homotopy_class R N n A U W f g (H f g) 1%N.
  exact: (conj hh.1 (hh.2 1%N)).
have hAffine s y : A s -> U y ->
    @current_homotopy_slice_map R N n (H f g) s y = (1-s)*:f y+s*:g y.
  by move=> _ _; exact: (CurrentAffineHomotopy.laws f g).
(* Federer 4.1.9, pp. 363–364, identifies both derivatives. *)
have hVel := @current_affine_homotopy_time_velocity R N n A U W f g
  (H f g) hh hAffine t x Logic.I hx.
rewrite /current_homotopy_time_velocity hz in hVel.
have hSlice := @current_homotopy_slice_differential R N n A U W f g
  (H f g) hClass t x Logic.I hx.
have hSpace := @current_affine_homotopy_space_differential R N n A U W f g
  (H f g) hh hAffine t x Logic.I hx.
rewrite hz hSpace in hSlice.
have [ht0 ht1] := andP ht.
have ht' : 0 <= t <= 1 := ht.
have hComp : 0 <= 1-t by rewrite subr_ge0.
have hOp : Op (hom_comp (DH f g z) E) <= L.
  rewrite -hSlice.
  apply: (le_trans (@euclidean_operator_convex_bound R N n _ _ t ht')).
  have hConv := lerD (ler_wpM2l hComp hfD) (ler_wpM2l ht0 hgD).
  have hSum : (1-t)*L+t*L = L by ring.
  by rewrite hSum in hConv.
split; first exact: hVel.
split; first exact: hOp.
apply: hom_operator_norm_least.
  exact: addr_ge0 (inner_norm_nonnegative (@euclidean_inner_productP R n) _) hLf.1.
move=> w.
have hw : w = tcoord w *: v + E (q w).
  rewrite {1}(@euclidean_block_linear_decomposition R 1 N w).
  change (@euclidean_first_injection_map R 1 N (p w) + E (q w) = tcoord w *: v + E (q w)).
  have hCoord : p w = tcoord w *: (@euclidean_one_embed R 1).
    rewrite -{1}(@euclidean_one_projectK R (p w)).
    apply/ffunP=> i.
    change (euclidean_one_embed (tcoord w) i = (tcoord w *: euclidean_one_embed (1:R)) i).
    rewrite /euclidean_one_embed !ffunE.
    exact: esym (mulr1 (tcoord w)).
  by rewrite {1}hCoord (linZ (hom_linear (@euclidean_first_injection_map R 1 N))).
have hDh : DH f g z w =
    tcoord w *: (g x - f x) + (hom_comp (DH f g z) E) (q w).
  by rewrite {1}hw (linD (hom_linear (DH f g z))) (linZ (hom_linear (DH f g z))) hVel hom_compE.
have hBlock := @coarea_block_projection_norms R 1 N w.
have hTime : `|tcoord w| <= NZ w.
  by move: hBlock.1; rewrite euclidean_one_norm_coordinate.
rewrite hDh.
apply: (le_trans (inner_norm_triangle (@euclidean_inner_productP R n) _ _)).
rewrite inner_normZ.
have h1 := ler_wpM2r (inner_norm_nonnegative (@euclidean_inner_productP R n) (g x-f x)) hTime.
have hOpBound : NY ((hom_comp (DH f g z) E) (q w)) <=
    Op (hom_comp (DH f g z) E) * NX (q w).
  exact: hom_operator_norm_bound.
have h2 := le_trans hOpBound
  (le_trans (ler_wpM2r (inner_norm_nonnegative (@euclidean_inner_productP R N) _) hOp)
    (ler_wpM2l hLf.1 hBlock.2)).
have hSum := lerD h1 h2.
by apply: (le_trans hSum); rewrite mulrDl [NZ w * _]mulrC.
Qed.

Variable K : smooth_compact_set hNX U.
Variables f g : X -> Y.
Variable L : R.
Hypotheses (hF : @is_locally_metric_lipschitz R XT YT U f)
  (hG : @is_locally_metric_lipschitz R XT YT U g).
Hypotheses (hLKf : @is_metric_lipschitz_bound R XT YT (smooth_compact_carrier K) f L)
  (hLKg : @is_metric_lipschitz_bound R XT YT (smooth_compact_carrier K) g L).
Local Notation KC := (@current_compact_time_cylinder R N A U (slice_time_full_interval R) K).

(** Source for [slice_time_affine_smooth_approximation]: the
    approximation in Federer 4.3.9 (3), p. 446.
    Apply Kirszbraun's theorem (2.10.43, p. 201) on K
    before convolution (4.1.2, pp. 346–347), retaining the
    two original Lipschitz bounds on K. The resulting affine
    smoothings satisfy the admissibility of 4.1.14, p. 370,
    on the exact cylinder [0,1] times K. *)
Lemma slice_time_affine_smooth_approximation :
  exists a b : nat -> X -> Y,
    (forall i, norm_class_all_orders hNX hNY U (a i) /\
      norm_class_all_orders hNX hNY U (b i)) /\
    (forall i, @is_metric_lipschitz_bound R XT YT U (a i) L /\
      @is_metric_lipschitz_bound R XT YT U (b i) L) /\
    (forall eps : R, 0 < eps -> exists M : nat, forall i, (M <= i)%N ->
      forall x, smooth_compact_carrier K x ->
        NY (a i x-f x) < eps /\ NY (b i x-g x) < eps) /\
    @is_current_smooth_approximation R N.+1 n V W KC (H f g) (fun i => H (a i) (b i)).
Proof.
have [Zf [a hA]] := @current_global_smooth_approximation_exists R N n U W hU hW
  K f L hLKf (fun _ _ => Logic.I).
have [Zg [b hB]] := @current_global_smooth_approximation_exists R N n U W hU hW
  K g L hLKg (fun _ _ => Logic.I).
have [F hFc] := global_smooth_uniform hA ltr01.
have [G hGc] := global_smooth_uniform hB ltr01.
pose j i := (maxn F G + i)%N.
pose a' i := a (j i).
pose b' i := b (j i).
have hClass i : norm_class_all_orders hNX hNY U (a' i) /\
    norm_class_all_orders hNX hNY U (b' i).
  split=> k.
  - exact: (@norm_class_open_restriction R X Y NX NY hNX hNY setT U
      (a' i) k (fun _ _ => Logic.I) hU (global_smooth_class hA (j i) k)).
  - exact: (@norm_class_open_restriction R X Y NX NY hNX hNY setT U
      (b' i) k (fun _ _ => Logic.I) hU (global_smooth_class hB (j i) k)).
have hBounds i : @is_metric_lipschitz_bound R XT YT U (a' i) L /\
    @is_metric_lipschitz_bound R XT YT U (b' i) L.
  split.
  - split; first exact: hLKf.1.
    by move=> x y _ _; exact: global_smooth_lipschitz hA (j i) x y.
  - split; first exact: hLKg.1.
    by move=> x y _ _; exact: global_smooth_lipschitz hB (j i) x y.
have hTail eps : 0 < eps -> exists M : nat, forall i, (M <= i)%N ->
    forall x, smooth_compact_carrier K x -> NY (a' i x-f x) < eps /\ NY (b' i x-g x) < eps.
  move=> heps.
  have [F' hF'] := global_smooth_uniform hA heps.
  have [G' hG'] := global_smooth_uniform hB heps.
  exists (maxn F' G')=> i hi x hx.
  have hij : (i <= j i)%N by rewrite /j leq_addl.
  split.
  - exact: hF' (j i) (leq_trans (leq_maxl F' G') (leq_trans hi hij)) x hx.
  - exact: hG' (j i) (leq_trans (leq_maxr F' G') (leq_trans hi hij)) x hx.
have hImageBound : exists C : R, 0 <= C /\ forall x,
    smooth_compact_carrier K x -> NY (g x-f x) <= C.
  pose hKf := @current_lipschitz_compact_image R N n U W hU f
    (fun _ _ => Logic.I) hF K.
  pose hKg := @current_lipschitz_compact_image R N n U W hU g
    (fun _ _ => Logic.I) hG K.
  have [C hC] := @admissible_compact_norm_bound R n
    _ (smooth_compact_is_compact hKf).
  have [D hD] := @admissible_compact_norm_bound R n
    _ (smooth_compact_is_compact hKg).
  exists (`|D| + `|C|); split; first exact: addr_ge0 (normr_ge0 _) (normr_ge0 _).
  move=> x hx.
  have hfx : smooth_compact_carrier hKf (f x)
    by rewrite /hKf current_lipschitz_compact_image_carrier; exists x.
  have hgx : smooth_compact_carrier hKg (g x)
    by rewrite /hKg current_lipschitz_compact_image_carrier; exists x.
  apply: (le_trans (inner_norm_triangle (@euclidean_inner_productP R n) _ _)).
  by rewrite inner_normN; apply: lerD; [exact: le_trans (hD _ hgx) (ler_norm D)|
    exact: le_trans (hC _ hfx) (ler_norm C)].
have [C [hC hImageC]] := hImageBound.
exists a',b'; split; first exact: hClass.
split; first exact: hBounds.
split; first exact: hTail.
constructor.
- by move=> i z _.
- move=> i; exact: (@current_affine_ambient_homotopy R N n U hU (a' i) (b' i)
    (hClass i).1 (hClass i).2).2.
- exists (C+2+L); split; first by have := hLKf.1; lra.
  move=> i z hz.
  have [ht hx] : (0 <= tcoord z <= 1) /\ smooth_compact_carrier K (q z) := hz.
  have hxU := smooth_compact_in_domain K (q z) hx.
  have hOp := (@slice_time_affine_partial_bounds (a' i) (b' i) L
    (hClass i).1 (hClass i).2 (hBounds i).1 (hBounds i).2 z ht hxU).2.2.
  apply: (le_trans hOp); apply: lerD; last exact: lexx.
  have h1 := hFc (j i) (leq_trans (leq_maxl F G) (leq_addr i _)) _ hx.
  have h2 := hGc (j i) (leq_trans (leq_maxr F G) (leq_addr i _)) _ hx.
  set x := q z in h1 h2 *.
  have hSpace : (g x-f x)+(f x-a' i x) = g x-a' i x by rewrite addrA subrK.
  have -> : b' i x - a' i x = (b' i x-g x) + ((g x-f x) + (f x-a' i x)).
    by rewrite hSpace addrA subrK.
  have hTriangle := inner_norm_triangle (@euclidean_inner_productP R n)
    (b' i x-g x) ((g x-f x)+(f x-a' i x)).
  have hTriangle' := inner_norm_triangle (@euclidean_inner_productP R n) (g x-f x) (f x-a' i x).
  rewrite (real_seminorm_subtract hNY.1 (f x) (a' i x)) in hTriangle'.
  have := hImageC x hx.
  change (is_true (NY (a' i x-f x) < 1)) in h1.
  change (is_true (NY (b' i x-g x) < 1)) in h2.
  lra.
- move=> eps hEps.
  have hHalf : 0 < eps/2 by lra.
  have [M hM] := hTail _ hHalf.
  exists M=> i hi z [ht hx].
  pose t := tcoord z.
  pose x := q z.
  have [ht0 ht1] := andP ht.
  have hT0 : 0 <= t := ht0.
  have hT1 : t <= 1 := ht1.
  have [hAerr hBerr] := hM i hi x hx.
  have hDiff : H (a' i) (b' i) z - H f g z =
      (1-t)*:(a' i x-f x) + t*:(b' i x-g x).
    rewrite !current_affine_homotopy_coordinates /t /x !scalerBr.
    by rewrite opprD addrACA.
  rewrite hDiff.
  apply: (le_lt_trans (inner_norm_triangle (@euclidean_inner_productP R n) _ _)).
  have hFirst : 0 <= 1-t by rewrite subr_ge0.
  have hFirst' : 1-t <= 1 by lra.
  rewrite !inner_normZ (ger0_norm hFirst) (ger0_norm hT0).
  have hAE := ler_wpM2r
    (inner_norm_nonnegative (@euclidean_inner_productP R n) (a' i x - f x)) hFirst'.
  have hBE := ler_wpM2r
    (inner_norm_nonnegative (@euclidean_inner_productP R n) (b' i x - g x)) hT1.
  rewrite mul1r in hAE.
  rewrite mul1r in hBE.
  have hSum : NY (a' i x - f x) + NY (b' i x - g x) < eps.
    rewrite (splitr eps).
    exact (ltrD hAerr hBerr).
  change ((1 - t) * NY (a' i x - f x) + t * NY (b' i x - g x) < eps).
  exact (le_lt_trans (lerD hAE hBE) hSum).
Qed.
End SliceTimeAffineBounds.

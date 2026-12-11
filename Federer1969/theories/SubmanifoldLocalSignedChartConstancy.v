(** Federer (1969), 4.1.31(2), pp.389–390:
    near any original manifold point, the
    locally flat current is one real multiple
    of the actual compact coordinate chart.
    This is the printed scalar localisation,
    top-degree constancy and section-recovery argument. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm InnerMetric InnerNormTopologyAdapters HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct NormOpenTopology
  LipschitzUP LipschitzBasic CurrentSpaces
  CurrentBoundary CurrentContraction CurrentSupportGeometry CurrentSupportAgreement
  CurrentOpenRestriction CurrentOpenConstantDensity SmoothTestSpaces
  FlatCurrentsUP EuclideanCharacteristicCurrent NormCoordinateSystemUP
  SubmanifoldCompactChartUP SubmanifoldCompactChartCurrent
  SubmanifoldChartCutoff SubmanifoldConnectedCoordinatePatch
  SubmanifoldCoordinateChartImage CurrentCharacteristicInteriorAgreement
  CurrentFlatTopCoordinateConstancy
  NormBoundedLinearTopology NormOpenDomainLaws MetricClosedBalls.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Section LocalSignedChartConstancy.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X := (R_n R n).
Local Notation S := (R_n R m).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NS := (inner_norm (@euclidean_inner_productP R m)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNS := (inner_norm_real_norm (@euclidean_inner_productP R m)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation ST := (real_norm_metric_space hNS).
Local Notation SI := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation FullS := (fun _ : S=>True).
Local Notation hFullS := (fun (u : S) (_ : True)=>norm_full_domain_interior NS u).
Variables U B : set X.
Hypothesis hU : forall x,U x->norm_domain_interior NX U x.
Variable b : X.
Hypothesis hb : B b.
Variables T0 : set X.
Variables V0 : set S.
Variables (phi : X->S) (psi : S->X).
Variables (T : set X) (Z : set S) (c : S) (r : R).
Variables (Phi : X->S) (F : S->X).
Hypothesis hPatch : @is_submanifold_compact_coordinate_patch R n m U B b
  T0 V0 phi psi T Z c r Phi F.
Variable Gamma : @current_space R h2 n U hU m.
Hypothesis hLocal : @is_locally_flat_current R h2 n m U hU Gamma.
Hypothesis hBoundary : @current_support R h2 n U hU j
  (@current_boundary R h2 n j U hU Gamma) `<=` U `\` B.
Hypothesis hManifold : forall x,T x->@current_support R h2 n U hU m Gamma x->B x.
Local Notation P := (@submanifold_compact_chart_current R h2 n j U B hU b
  T0 V0 phi psi T Z c r Phi F hPatch).

(** Source for [submanifold_local_signed_chart_constancy]:
    all comparisons concern the original tests
    supported in the returned open neighbourhood.
    Neither finite mass of Gamma nor a
    global integration representation is a premise.
    See Federer 4.1.31(2), pp. 389–390. *)
Theorem submanifold_local_signed_chart_constancy :
  exists k : R, exists O : set X,
    @open XT O /\ O b /\ O `<=` T /\
    forall alpha : @current_test_space R h2 n U hU m,
      @current_test_support R h2 n m U hU alpha `<=` O ->
      @current_value R h2 n U hU m Gamma alpha=
        k*@current_value R h2 n U hU m P alpha.
Proof.
have [gamma [W [hW [hWb [hWT [hGamma [hOne
    [hCutFlat [hCutSupport [hCutBoundary hCutAgree]]]]]]]]]] :=
  @submanifold_chart_cutoff_exists R h2 n j U B hU b
    T0 V0 phi psi T Z c r Phi F hPatch Gamma hLocal hBoundary hManifold.
pose Cut := @current_contraction R h2 n 0%N m U hU
  (smooth_test_inclusion (@current_smooth_space_laws R h2 n U hU 0%N) gamma) Gamma.
have [D [N [hD [hDConnected [hDb [hDV [hN [hNb [hNW
    [hImage [hRelative hConnected]]]]]]]]]]] :=
  @submanifold_connected_coordinate_patch_exists R n m U B b
    T0 V0 phi psi T Z c r Phi F hPatch hb W hW hWb hWT.
have hZOpen : @open ST Z := (@inner_norm_openP R S
  (@euclidean_inner_product R m) (@euclidean_inner_productP R m) Z).1
  (compact_coordinate_source_open hPatch).
pose hZ := fun u (hu : Z u)=>
  (@norm_domain_interior_neighbourhood R S NS hNS Z u).2
    (open_nbhs_nbhs (conj hZOpen hu)).
pose A := @metric_closed_ball R SI c r.
pose hA := @submanifold_compact_coordinate_source_measurable R m c r.
pose Source := @euclidean_characteristic_current R h2 m A hA.
pose J := @current_open_restriction R h2 m m Z FullS hZ hFullS
  (fun _ _=>Logic.I) Source.
have hJ := @submanifold_coordinate_characteristic_flat R h2 n j U B b
  T0 V0 phi psi T Z c r Phi F hPatch hZ.
pose hPsiImage := fun u (hu : Z u)=>compact_coordinate_inverse_image hPatch hu.
pose hPhiImage := fun x (_ : U x)=>compact_coordinate_forward_extension_image hPatch x.
pose hPsiLocal := @metric_lipschitz_is_local R ST XT Z psi
  (compact_coordinate_inverse_lipschitz hPatch).
have hPhiLip : @is_metric_lipschitz R XT ST U Phi.
  have [L [hL hBound]] := compact_coordinate_forward_extension_lipschitz hPatch.
  exists L; split; first exact: hL.
  exact: (@metric_lipschitz_bound_restrict R XT ST setT U Phi L
    (fun _ _=>Logic.I) hBound).
pose hPhiLocal := @metric_lipschitz_is_local R XT ST U Phi hPhiLip.
have hTT0 : T `<=` T0 := compact_coordinate_target_subset hPatch.
have hZV0 : Z `<=` V0 := compact_coordinate_source_subset hPatch.
have hSection : forall x,@current_support R h2 n U hU m Cut x->psi (Phi x)=x.
  move=> x hx; have [hxB hxT] := @hCutSupport x hx.
  rewrite (compact_coordinate_forward_extension_agreement hPatch hxT).
  exact (norm_coordinate_base_inverse (compact_coordinate_original_chart hPatch) hxB (@hTT0 x hxT)).
have hInjective : forall u v,Z u->Z v->psi u=psi v->u=v.
  move=> u v hu hv hEqual; have h := congr1 phi hEqual.
  by rewrite (norm_coordinate_cancel (compact_coordinate_original_chart hPatch)
    (@hZV0 u hu))
    (norm_coordinate_cancel (compact_coordinate_original_chart hPatch)
      (@hZV0 v hv)) in h.
have hDA : D `<=` A by move=> u hu; exact: ltW (@hDV u hu).
have hDZ : D `<=` Z.
  exact (subset_trans hDA (compact_coordinate_source_compact_inside hPatch)).
have hDW : forall u,D u->W (psi u).
  move=> u hu; have hIn : (B `&` N) (psi u).
    rewrite -hImage; by exists u.
  exact: @hNW (psi u) hIn.2.
have hCutBoundaryAway : @current_support R h2 n U hU j
    (@current_boundary R h2 n j U hU Cut) `<=` U `\` W.
  move=> x hx; split; [exact: hx.1|exact: (@hCutBoundary x hx).2].
have hReference : forall alpha : @current_test_space R h2 m Z hZ m,
    @current_test_support R h2 m m Z hZ alpha `<=` D ->
    @current_value R h2 m Z hZ m J alpha=
      @current_value R h2 m Z hZ m (@euclidean_fundamental_current_open R h2 m Z hZ) alpha.
  exact: (@current_characteristic_interior_test_agreement R h2 m Z hZ A hA D hDA).
have [k hComparison] := @current_flat_top_coordinate_constancy R h2 n j
  U Z hU hZ Phi psi hPhiImage hPsiImage hPhiLocal hPsiLocal Cut hCutFlat J hJ
  D W hSection hInjective hD hDConnected hDZ hDW hCutBoundaryAway hReference.
have hImageJ := @submanifold_coordinate_chart_image R h2 n j U B hU b
  T0 V0 phi psi T Z c r Phi F hPatch hZ hJ.
rewrite hImageJ in hComparison.
have hbImage : (psi @` D) b.
  exists (phi b); first exact: hDb.
  exact (norm_coordinate_base_inverse (compact_coordinate_original_chart hPatch) hb
    (@hTT0 b (compact_coordinate_base hPatch))).
have hNot : ~@current_support R h2 n U hU m (Cut-k*:P) b.
  move=> h; exact: (@hComparison b h).2 hbImage.
have hTU : T `<=` U := subset_trans
  (@subset_closure (inner_metric_space (@euclidean_inner_productP R n)) T)
  (compact_coordinate_target_closure_inside hPatch).
have hbU : U b := @hTU b (compact_coordinate_base hPatch).
have [O [hO [hOb [hOU hNear]]]] := @current_agreement_near_point R h2 n m
  U hU Cut (k*:P) b hbU hNot.
exists k,(O `&` W); split; first exact: openI hO hW.
split; first by split.
split; first by move=> x hx; exact: @hWT x hx.2.
move=> alpha hAlpha.
have hAlphaW : @current_test_support R h2 n m U hU alpha `<=` W.
  by move=> x hx; exact: (@hAlpha x hx).2.
have hAlphaO : @current_test_support R h2 n m U hU alpha `<=` O.
  by move=> x hx; exact: (@hAlpha x hx).1.
have hNearValue := hNear alpha hAlphaO.
rewrite (linZ (hom_linear (@current_value R h2 n U hU m))) hom_scaleE in hNearValue.
exact: eq_trans (esym (hCutAgree alpha hAlphaW)) hNearValue.
Qed.
End LocalSignedChartConstancy.

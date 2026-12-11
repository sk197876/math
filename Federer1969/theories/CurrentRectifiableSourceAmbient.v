(** Federer (1969), 4.1.30, pp. 387–388:
    regard the compact source field as an
    ambient Hausdorff-density current, then restrict to U.
    The earlier source action, support and flatness
    laws recover the exact original current. No
    global condition on a source map is imposed. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentSpaces CurrentSupportGeometry
  CurrentOpenRestriction SmoothCompactSet CurrentLipschitzCompactImage FlatCurrentsUP
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP CurrentRectifiableSourceSealed
  CurrentRectifiableSourceBasic CurrentRectifiableSourceSupport CurrentRectifiableSourceFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_source_ambient_exists]: the
    source reduction to the ambient Euclidean space
    in 4.1.30, p. 388. Its field
    action, flatness, compact support and literal open
    restriction are all conclusions of the original
    inputs, including empty U and dimension zero. *)
Theorem current_rectifiable_source_ambient_exists (R:realType)
    (h2:(1+1:R)!=0) n m (U:set (R_n R n))
    (hU:forall x,U x->norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K:smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (T:@current_space R h2 n U hU m):
  @is_current_rectifiable_field R h2 n m U K xi->
  @is_current_rectifiable_source R h2 n m U hU xi T->
  let Full:=fun _ : R_n R n=>True in
  let hFull:=fun (x:R_n R n) (_:True)=>
    norm_full_domain_interior (inner_norm (@euclidean_inner_productP R n)) x in
  exists S:@current_space R h2 n Full hFull m,
    @is_current_rectifiable_source R h2 n m Full hFull xi S /\
    @is_flat_current R h2 n m Full hFull S /\
    @current_support R h2 n Full hFull m S `<=` smooth_compact_carrier K /\
    @current_open_restriction R h2 n m U Full hU hFull (fun _ _=>Logic.I) S=T.
Proof.
move=>hXi hT Full hFull.
pose hKFull:=fun (x:R_n R n) (_:smooth_compact_carrier K x)=>Logic.I.
pose L:=@current_compact_index_in_open R n U Full K hKFull.
have hCarrier:smooth_compact_carrier K=smooth_compact_carrier L by reflexivity.
have hXiFull:@is_current_rectifiable_field R h2 n m Full L xi:=
  @current_rectifiable_field_compact_reindex R h2 n m U Full K L xi hCarrier hXi.
pose S:=@CurrentRectifiableSource.value R h2 n m Full hFull L xi hXiFull.
have hS:=@CurrentRectifiableSource.laws R h2 n m Full hFull L xi hXiFull.
exists S;split;first exact:hS.
split;first exact:(@current_rectifiable_source_flat R h2 n m Full hFull L xi hXiFull).
split.
- exact:(@current_rectifiable_source_support R h2 n m Full hFull L xi S hXiFull hS).
- exact:(@current_rectifiable_source_unique R h2 n m U hU xi _ T
    (@current_rectifiable_source_open_restriction R h2 n m U Full hU hFull
      (fun _ _=>Logic.I) xi S hS) hT).
Qed.

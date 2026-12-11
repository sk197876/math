(** Federer (1969), 4.1.30, p. 388:
    the three chart-transfer displays use the original
    local map, even when a global extension
    is used to obtain the charts. Locality
    of 3.1.11 preserves the composite differential;
    the original partial approximate map retains W. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocalAgreement NormBoundedLinearTopology
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP LipschitzBasic MetricLocalLipschitzContinuity
  PartialFunctionUP PartialFunctionBasic PartialFunctionSourceRestriction
  PartialSourceTotalAgreement RectifiableDifferentialChartUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [rectifiable_differential_chart_open_agreement]: the
    original differential-chart identities in 4.1.30,
    p. 388, are unchanged by replacing G
    on an open neighbourhood of W. The
    partial approximate derivative still has its exact
    original domain; no ambient total differential of
    G and no extension equality outside W is assumed. *)
Theorem rectifiable_differential_chart_open_agreement (R:realType) m n nu
    (W:set (R_n R n)) (C:set (R_n R m))
    (psi:R_n R m->R_n R n)
    (F G:R_n R n->R_n R nu) (N:set (R_n R n)):
  @is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R m))
    (inner_metric_space (@euclidean_inner_productP R n)) setT psi->
  @open (inner_metric_space (@euclidean_inner_productP R n)) N->
  W `<=` N->(forall x,N x->F x=G x)->psi @` C `<=` W->
  forall w,@is_rectifiable_differential_chart_point R m n nu W C psi F w->
    @is_rectifiable_differential_chart_point R m n nu W C psi G w.
Proof.
move=>hLip hN hWN hAgreement hCW w
  [a [D [H [d [hA [hPoint [hInjective [hPsi [hComposite [hCone [hApprox hChain]]]]]]]]]]].
pose NX:=inner_norm (@euclidean_inner_productP R m).
pose NY:=inner_norm (@euclidean_inner_productP R n).
pose NZ:=inner_norm (@euclidean_inner_productP R nu).
pose hNX:=inner_norm_real_norm (@euclidean_inner_productP R m).
pose hNY:=inner_norm_real_norm (@euclidean_inner_productP R n).
have hPsiN:N (psi a).
  apply:hWN;apply:hCW;by exists a.
have hNeighbourhood:@nbhs _ (real_norm_metric_space hNY) (psi a) N:=
  open_nbhs_nbhs (conj hN hPsiN).
have hContinuous:=@metric_local_lipschitz_continuous_whole R
  (inner_metric_space (@euclidean_inner_productP R m))
  (inner_metric_space (@euclidean_inner_productP R n)) psi
  (@metric_lipschitz_is_local R (inner_metric_space (@euclidean_inner_productP R m))
    (inner_metric_space (@euclidean_inner_productP R n)) setT psi hLip).
have hPreimage:@nbhs _ (real_norm_metric_space hNX) a [set z|N (psi z)].
  exact:(hContinuous a N hNeighbourhood).
have[r [hR hInto]]:=(@norm_domain_interior_neighbourhood R (R_n R m) NX hNX
  [set z|N (psi z)] a).2 hPreimage.
have hCompositeG:has_norm_differential NX NZ setT (fun z=>G (psi z)) a H.
  apply:(@norm_differential_local_agreement R (R_n R m) (R_n R nu) NX NZ hNX
    setT setT (fun z=>F (psi z)) (fun z=>G (psi z)) a H r hR _ _ hComposite).
  - by move=>h hNear;split.
  - move=>h hNear _;exact:(@hAgreement (psi (a+h)) (@hInto h hNear)).
have hMaps:=@partial_source_total_agreement (R_n R n) (R_n R nu) W F G
  (fun x hx=>@hAgreement x (@hWN x hx)).
have hApproxG:=hApprox;rewrite hMaps in hApproxG.
exists a,D,H,d;split;first exact:hA.
split;first exact:hPoint.
split;first exact:hInjective.
split;first exact:hPsi.
split;first exact:hCompositeG.
split;first exact:hCone.
by split.
Qed.

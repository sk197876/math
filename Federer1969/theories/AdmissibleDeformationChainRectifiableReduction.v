(** Federer (1969), 4.2.2, p. 398, supporting "If T is rectifiable, so
    are f_{#u}T and H_u(f,g)T": reduction of the rectifiability of the
    affine chain h#([0,1] x T) of 4.1.14, pp. 371-372, to the
    rectifiability of the interval product [0,1] x T.  Federer uses
    tacitly that [0,1] x T belongs to R_{m+1} whenever T belongs to R_m
    (4.1.24, p. 380, with 4.1.8, p. 361, and 4.1.11, p. 366).  The
    library has no such theorem: the Cartesian product commutes with
    pushforwards only for globally smooth maps
    (CurrentCartesianProductPushforward.v), not for the Lipschitz
    images that define R_m.  We therefore state this fact as the
    predicate [current_time_product_rectifiable_law] and prove: if it
    holds, the affine chain of a rectifiable flat current is
    rectifiable.  The chain is the Lipschitz image of the product on an
    open time-source neighbourhood (4.1.14), the restriction of T to
    that neighbourhood is rectifiable (4.1.29, p. 386), and Lipschitz
    images of rectifiable currents are rectifiable (4.1.24, p. 380).
    The law itself is proved in
    AdmissibleDeformationIntervalProductRectifiable.v
    ([current_time_product_rectifiable_law_holds]). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct LipschitzUP SmoothCompactSet
  SmoothCompactNeighbourhoods CurrentSpaces FlatCurrentsUP
  CurrentOpenRestriction CurrentHomotopyUP CurrentHomotopyDomain
  CurrentHomotopyTimeSegment FiniteCoordinates
  CurrentCartesianDomain CurrentCartesianProductSealed
  CurrentAffineHomotopySealed CurrentFlatLipschitzPushforwardSealed
  CurrentLipschitzAffineChainUP CurrentLipschitzAffineChainSealed
  CurrentLipschitzAffineNeighbourhood CurrentAffineNeighbourhoodProductFlat
  IntegralCurrentClassesUP RectifiableCurrentApproximationUP
  RectifiableCurrentOpenNeighbourhood RectifiableCurrentPushforward
  AdmissibleDeformationRectifiableRestriction
  AdmissibleDeformationRectifiableIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ChainRectifiableReduction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).

(** Source for [current_time_product_rectifiable_law]: [0,1] x T is
    rectifiable on A x W for every rectifiable current T on W, every
    open W and every open time interval A containing [0,1]; this is the
    fact used without comment in Federer 4.2.2, p. 398 ("so are ...
    H_u(f,g)T"), cf. 4.1.24, p. 380, 4.1.8, p. 361, and 4.1.11,
    p. 366.  It is a hypothesis of the theorems below; it is proved in
    AdmissibleDeformationIntervalProductRectifiable.v. *)
Definition current_time_product_rectifiable_law : Prop :=
  forall (A : set R) (hA : @is_homotopy_parameter_interval R A)
    (W : set X) (hW : forall x, W x -> norm_domain_interior NX W x)
    (p : nat) (Q : @current_space R h2 n W hW p),
  @is_rectifiable_current R h2 n W hW p Q ->
  @is_rectifiable_current R h2 (1 + n)%N
    (@current_homotopy_product_domain R n A W)
    (@current_cartesian_domain_open R 1%N n
      (@current_homotopy_time_domain R A) W
      (@current_homotopy_time_domain_open R A hA) hW) (1 + p)%N
    (@CartesianCurrentProduct.value R h2 1%N n 1%N p
      (@current_homotopy_time_domain R A) W
      (@current_homotopy_time_domain_open R A hA) hW
      (@current_homotopy_time_segment R A hA h2) Q).

Variable nu : nat.
Local Notation Y := (R_n R nu).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Variables (U : set X) (V : set Y).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Variables f g : X -> Y.
Hypothesis hFLocal : @is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U f.
Hypothesis hGLocal : @is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) U g.

(** Source for [current_lipschitz_affine_chain_rectifiable]: if
    [current_time_product_rectifiable_law] holds, the affine chain
    h#([0,1] x T) of 4.1.14, p. 372, of a rectifiable flat current T is
    rectifiable; supporting Federer 4.2.2, p. 398. *)
Theorem current_lipschitz_affine_chain_rectifiable p
    (T : @current_space R h2 n U hU p)
    (hFlat : @is_flat_current R h2 n p U hU T)
    (hBand : forall t x, 0 <= t <= 1 -> @current_support R h2 n U hU p T x ->
      V ((1 - t) *: f x + t *: g x)) :
  current_time_product_rectifiable_law ->
  @is_rectifiable_current R h2 n U hU p T ->
  @is_rectifiable_current R h2 nu V hV (1 + p)%N
    (@CurrentLipschitzAffineChain.value R h2 n nu p U V hU hV f g hFLocal
      hGLocal T hFlat hBand).
Proof.
move=> hLaw hRect.
have [A [hA [W1 [hW1 [hW1U [hSupport hBand1]]]]]] :=
  @current_lipschitz_affine_neighbourhood_exists R h2 n nu p U V hU hV f g
    hFLocal hGLocal T hFlat hBand.
have hProduct := @current_affine_neighbourhood_product_flat R h2 n p A hA U
  W1 hU hW1 hW1U T hFlat hSupport.
rewrite ((CurrentLipschitzAffineChain.laws R h2 n nu p U V hU hV f g hFLocal
  hGLocal T hFlat hBand).2 A hA W1 hW1 hW1U hSupport hBand1 hProduct).
rewrite /current_affine_neighbourhood_pushforward.
have hCompact := rectifiable_current_compact_support hRect.
pose J := @Build_smooth_compact_set R X NX hNX W1
  (@current_support R h2 n U hU p T) hSupport hCompact.
have [E hE] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W1 hW1 J.
pose E1 := @Build_smooth_compact_set R X NX hNX U
  (smooth_compact_carrier E)
  (fun x hx => hW1U x (smooth_compact_in_domain E x hx))
  (smooth_compact_is_compact E).
have hE1 : @is_rectifiable_current_supported_in R h2 n p U hU E1 T.
  exact: (@rectifiable_current_interior_index R h2 n U hU p E1 T hRect hE).
have hEW : smooth_compact_carrier E1 `<=` W1 := smooth_compact_in_domain E.
have hRestriction := @rectifiable_current_open_neighbourhood R h2 n p U W1 hU
  hW1 hW1U E1 hEW T hE1.
have hRect1 : @is_rectifiable_current R h2 n W1 hW1 p
    (@current_open_restriction R h2 n p W1 U hW1 hU hW1U T).
  by eexists; exact: hRestriction.
have [K hK] := hLaw A hA W1 hW1 p _ hRect1.
eexists; exact: (@rectifiable_current_lipschitz_pushforward R h2 (1 + n)%N nu
  (1 + p)%N _ V _ hV _ _ _ K _ hProduct hK).
Qed.
End ChainRectifiableReduction.

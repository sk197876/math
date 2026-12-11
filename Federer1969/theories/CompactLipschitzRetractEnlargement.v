(** Federer (1969), 4.1.29, p. 387: every compact subset K of an open
    U in R^n lies in the interior of a compact Lipschitz neighbourhood
    retract in U.  This is the separation property printed on p. 387
    ("If C c W c R^n, C is closed and W is open, then there exists a
    closed local Lipschitz neighborhood retract D such that C c Int D
    and D c W"), applied with C = K and W the interior of a compact
    neighbourhood of K in U (4.1.14, p. 370); D is compact as a closed
    subset of that neighbourhood, and the local retraction becomes a
    Lipschitz one on a smaller neighbourhood (4.1.29, p. 386).
    Federer uses this tacitly when he applies 4.3.2 (5), which assumes
    K to be a Lipschitz neighbourhood retract, to the arbitrary compact
    K of 4.3.2 (7), p. 440. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  EuclideanSubmanifoldUP SmoothCompactSet SmoothCompactNeighbourhoods
  LipschitzNeighbourhoodRetractUP LipschitzNeighbourhoodRetractBasic
  EuclideanRetractSeparation CompactLocalLipschitzRetract.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_lipschitz_retract_enlargement]: Federer
    4.1.29, p. 387, the separation property "there exists a closed
    local Lipschitz neighborhood retract D such that C c Int D and
    D c W", with C = K and W the interior of a compact neighbourhood of
    K in U (4.1.14, p. 370); supporting lemma supplying the tacit step
    of the proof of 4.3.2 (7), p. 440, where (5) is applied to an
    arbitrary compact K.  Recorded proof detail: D is compact, and the
    local retraction is restricted to U and made Lipschitz by
    compact_local_lipschitz_retract_is_lipschitz_retract (4.1.29,
    p. 386). *)
Theorem compact_lipschitz_retract_enlargement (R : realType) n
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U) :
  exists L : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U,
    (forall x, smooth_compact_carrier K x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n))
      (smooth_compact_carrier L) x) /\
    @is_metric_lipschitz_neighbourhood_retract R
      (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n)))
      U (smooth_compact_carrier L).
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
have [E hE] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU K.
pose W : set XT := interior (smooth_compact_carrier E : set XT).
have hKW : (smooth_compact_carrier K : set XT) `<=` W.
  move=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX _ x).1 (hE x hx).
have hKc : closed (smooth_compact_carrier K : set XT).
  exact: (compact_closed (@metric_hausdorff R XT)
    (smooth_compact_is_compact K)).
have [D [hD [hKD [hDW hRet]]]] := @euclidean_retract_separation R n
  (smooth_compact_carrier K) W hKc (@open_interior XT _) hKW.
have hDE : D `<=` smooth_compact_carrier E.
  by move=> x /hDW; exact: interior_subset.
have hDU : D `<=` U.
  by move=> x /hDE; exact: smooth_compact_in_domain.
have hDc : compact (D : set XT).
  exact: (subclosed_compact hD (smooth_compact_is_compact E) hDE).
pose L := @Build_smooth_compact_set R X NX hNX U D hDU hDc.
exists L; split.
  move=> x /hKD hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX D x).2 hx.
apply: (@compact_local_lipschitz_retract_is_lipschitz_retract R n U hU L).
have [W0 [r [[[O [hO hW0O]] hW0D hrD hfix] hLoc]]] := hRet.
exists (U `&` W0), r; split; first split.
- by exists O; split=> //; rewrite hW0O setTI.
- by move=> x hx; split; [exact (hDU x hx) | exact: hW0D].
- by move=> x [_ hx]; exact: hrD.
- exact: hfix.
- exact: (@metric_local_lipschitz_on_subset R XT XT W0 (U `&` W0) r
    (@subIsetr XT U W0) hLoc).
Qed.

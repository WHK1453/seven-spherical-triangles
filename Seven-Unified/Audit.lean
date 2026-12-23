import Seven.Unified

#print Seven.MainTheorem
#print Seven.Angles
#print Seven.tangent
#print Seven.Triangle
#print Seven.Hull
#print Seven.Four
#print Seven.S
#print Seven.V
#print Seven.I
#print Seven.N
#print Seven.hass_schlafly_5_12
#print Seven.Arrangement
#print Seven.SphericalTiles
#print Seven.GridObstruction
#print Seven.Grid
#print Seven.ChartRealization
#print Seven.Layout

#check Seven.lower_bound
#check Seven.Polar.strict_endpoints
#check Seven.first_of_grid
#check Seven.no_grid
#check Seven.optimal_angle
#check Seven.chart_realization
#check Seven.optimal_structure
#check Seven.hass_schlafly_5_12

#check Seven.Wedge.separation

#print axioms Seven.lower_bound
#print axioms Seven.triangle_interior
#print axioms Seven.antipodal
#print axioms Seven.grid_of_failure
#print axioms Seven.Polar.strict_endpoints
#print axioms Seven.Wedge.separation
#print axioms Seven.four_of_layout
#print axioms Seven.first_of_grid
#print axioms Seven.no_grid
#print axioms Seven.optimal_angle
#print axioms Seven.chart_realization
#print axioms Seven.optimal_structure
#print axioms Seven.hass_schlafly_5_12

#print Seven.Eight.Full
#print Seven.Eight.Common
#print Seven.Eight.ContainsRest
#print Seven.Eight.Shared
#print Seven.Eight.Strong
#print Seven.Eight.Rest
#print Seven.Eight.Trio
#print Seven.Eight.Fan
#print Seven.Eight.Wheel
#print Seven.Eight.TripleRow
#print Seven.Eight.Hinged
#print Seven.Eight.Tilt
#print Seven.Eight.Forms
#print Seven.Eight.ThreeCases
#print Seven.Eight.Slant
#print Seven.Eight.SwitchCriterion
#print Seven.Eight.Classified
#print Seven.Eight.Six
#print Seven.Eight.Deleted
#print Seven.Eight.Octahedral
#print Seven.Eight.Deforms
#print Seven.Eight.SectionEight
#print Seven.Eight.full_result
#check Seven.Eight.classification
#check Seven.Eight.both_unique
#check Seven.Eight.gap_equivalence
#check Seven.Eight.any_gaps
#check Seven.Eight.any_tilt
#check Seven.Eight.tilt_coordinates
#check Seven.Eight.arbitrary_replacement
#check Seven.Eight.Slant.poles
#check Seven.Eight.Slant.rigid_iff
#check Seven.Eight.counter_model
#check Seven.Eight.gap_law
#check Seven.Eight.turn_law
#check Seven.Eight.complete_classification
#check Seven.Eight.rigidity_counterexample
#check Seven.Eight.deformation
#check Seven.Eight.section_eight
#check Seven.Eight.full_result
#print axioms Seven.Eight.complete_classification
#print axioms Seven.Eight.any_gaps
#print axioms Seven.Eight.any_tilt
#print axioms Seven.Eight.rigidity_counterexample
#print axioms Seven.Eight.deformation
#print axioms Seven.Eight.section_eight
#print axioms Seven.Eight.full_result

#print Seven.Eight.IndependentNorth
#print Seven.Eight.Reorientation
#print Seven.Eight.SouthVertex
#print Seven.Eight.AxisLimit
#print Seven.Eight.ExactExample
#print Seven.Eight.AllParameters
#print Seven.Eight.AllMotions
#print Seven.Eight.Timed
#print Seven.Eight.Clock
#print Seven.Eight.Schedule
#print Seven.Eight.latter
#print Seven.Eight.RowRun
#print Seven.Eight.OrderedRun
#print Seven.Eight.Rotates
#print Seven.Eight.SO3
#print Seven.Eight.rot
#print Seven.Eight.rotationPath
#check Seven.Eight.complete_result
#print axioms Seven.Eight.complete_result

#check Seven.Eight.unified_result
#print axioms Seven.Eight.unified_result
#check Seven.Eight.moduli_path_connected
#print axioms Seven.Eight.moduli_path_connected
#check Seven.Eight.shared_turn
#print axioms Seven.Eight.shared_turn
#check Seven.Eight.synchronized_iff
#print axioms Seven.Eight.synchronized_iff
#print Seven.Eight.Optimal
#print Seven.Eight.Congruent
#print Seven.Eight.orbitSetoid
#print Seven.Eight.Moduli
#print Seven.Eight.orbit
#print Seven.Eight.FixedLabels
#print Seven.Eight.UniqueRotations
#print Seven.Eight.ExactStarts
#print Seven.Eight.EveryTurn
#print Seven.Eight.turnStart
#print Seven.Eight.SharedTurn
#print Seven.Eight.Synchronized
#print Seven.Eight.AllSynchronized

open Lean
set_option maxRecDepth 4096
run_cmd do
  let names : Array Name := #[
    ``Seven.endpoint_bound,
    ``Seven.Family.far,
    ``Seven.strict_lift,
    ``Seven.four_of_points,
    ``Seven.mem_poles,
    ``Seven.pole_unit,
    ``Seven.pole_disjoint,
    ``Seven.pole_boundary,
    ``Seven.many,
    ``Seven.axis,
    ``Seven.exclusive,
    ``Seven.total,
    ``Seven.Pole.miss,
    ``Seven.Pole.split,
    ``Seven.Pole.around,
    ``Seven.Short.within,
    ``Seven.Short.space,
    ``Seven.Short.clear,
    ``Seven.make_bank,
    ``Seven.bar_mk,
    ``Seven.bar_locate,
    ``Seven.bar_anchor,
    ``Seven.Bar.vert,
    ``Seven.Bar.neg,
    ``Seven.Bar.contact,
    ``Seven.apart_sets,
    ``Seven.np_ne,
    ``Seven.ns_disj,
    ``Seven.n_disj,
    ``Seven.s_disj,
    ``Seven.list_canonical,
    ``Seven.make_base,
    ``Seven.north_base,
    ``Seven.make_uncut,
    ``Seven.octant_triangles,
    ``Seven.coordinate_packing,
    ``Seven.right_attained,
    ``Seven.strict_reduction,
    ``Seven.upper_of_incidence,
    ``Seven.maximum_of_incidence,
    ``Seven.supremum_of_incidence,
    ``Seven.equality_frames,
    ``Seven.Trim.vanish,
    ``Seven.Trim.centers,
    ``Seven.make_cross,
    ``Seven.chart_realization,
    ``Seven.Trim.Site.infinite,
    ``Seven.Trim.select,
    ``Seven.axes,
    ``Seven.Compass.unit,
    ``Seven.Compass.neg,
    ``Seven.Compass.hor,
    ``Seven.Compass.full,
    ``Seven.Compass.half,
    ``Seven.Compass.plus,
    ``Seven.Compass.minus,
    ``Seven.Compass.inj,
    ``Seven.PointOnly.symm,
    ``Seven.EdgeAt.mem,
    ``Seven.EdgeAt.step,
    ``Seven.unit_of_support,
    ``Seven.PointOnly.boundary,
    ``Seven.boundary_kind,
    ``Seven.PointOnly.edge_inward,
    ``Seven.PointOnly.vertex,
    ``Seven.PointOnly.implications,
    ``Seven.EdgeAt.opposite,
    ``Seven.Trim.corner,
    ``Seven.Crossing.Side.three,
    ``Seven.Crossing.Side.two_at,
    ``Seven.Crossing.Side.two,
    ``Seven.Crossing.Side.one,
    ``Seven.Crossing.Side.sum,
    ``Seven.Crossing.Side.full,
    ``Seven.Crossing.Side.restricted,
    ``Seven.Crossing.Chart.both,
    ``Seven.Trim.any_corner,
    ``Seven.Trim.cut,
    ``Seven.Trim.survive,
    ``Seven.Parity.cyc,
    ``Seven.Parity.sw,
    ``Seven.Parity.rev,
    ``Seven.Parity.rel,
    ``Seven.Parity.mulbit,
    ``Seven.Parity.law,
    ``Seven.Parity.lin,
    ``Seven.Parity.nocross,
    ``Seven.Parity.rot,
    ``Seven.Parity.flip,
    ``Seven.Compass.orient,
    ``Seven.Compass.combo,
    ``Seven.Cone2.flip,
    ``Seven.Cone2.pos,
    ``Seven.Compass.between,
    ``Seven.Crossing.singleC,
    ``Seven.Crossing.fit,
    ``Seven.Crossing.Chart.force,
    ``Seven.Crossing.doubleC,
    ``Seven.Parity.vary,
    ``Seven.Parity.linear,
    ``Seven.Parity.dense_det,
    ``Seven.Parity.dense_gp,
    ``Seven.negatives,
    ``Seven.opp_apply,
    ``Seven.opp_strict,
    ``Seven.opp_closed,
    ``Seven.opp_vertex,
    ``Seven.swapSpecial,
    ``Seven.opp_apart,
    ``Seven.independent_triples,
    ``Seven.grid_of_failure,
    ``Seven.incidence_of_grid,
    ``Seven.indexing,
    ``Seven.ordered,
    ``Seven.list_poles,
    ``Seven.list_bars,
    ``Seven.list_short,
    ``Seven.Indexing.join,
    ``Seven.label_all,
    ``Seven.Parity.GP.unlink,
    ``Seven.Wedge.dot,
    ``Seven.Wedge.horizontal,
    ``Seven.Wedge.full,
    ``Seven.Wedge.half,
    ``Seven.Wedge.near,
    ``Seven.Wedge.short_or_wrap,
    ``Seven.Wedge.param,
    ``Seven.Wedge.ray,
    ``Seven.Wedge.arc,
    ``Seven.Wedge.family,
    ``Seven.Wedge.separation,
    ``Seven.single_support,
    ``Seven.in_both,
    ``Seven.apart_edge,
    ``Seven.Special.forceVertex,
    ``Seven.special_matching,
    ``Seven.Polar.D.width,
    ``Seven.Polar.D.interior,
    ``Seven.Polar.D.south,
    ``Seven.Polar.C.ortho,
    ``Seven.Polar.C.horizontal,
    ``Seven.Polar.C.range,
    ``Seven.Polar.C.trace_iff,
    ``Seven.Polar.C.interior,
    ``Seven.Polar.D.avoid,
    ``Seven.Polar.C.avoid,
    ``Seven.Uncut.box_diff,
    ``Seven.Uncut.wide_pair,
    ``Seven.Uncut.Base.cap,
    ``Seven.Uncut.Base.extremes,
    ``Seven.Uncut.Base.two,
    ``Seven.Uncut.Base.three,
    ``Seven.Uncut.fixed,
    ``Seven.Uncut.no_extra,
    ``Seven.Uncut.no_uncut,
    ``Seven.Parity.odd,
    ``Seven.Parity.GP.opposite,
    ``Seven.Parity.GP.oddRow,
    ``Seven.Parity.GP.impossible,
    ``Seven.Parity.nonplanar,
    ``Seven.no_grid,
    ``Seven.incidence,
    ``Seven.frame_of,
    ``Seven.vertex_closed,
    ``Seven.strict_closed,
    ``Seven.strict_ne,
    ``Seven.pos_coord,
    ``Seven.acute,
    ``Seven.veryAcute,
    ``Seven.hemisphere,
    ``Seven.closed_convex,
    ``Seven.strict_open,
    ``Seven.centre,
    ``Seven.small_step,
    ``Seven.mixed,
    ``Seven.antipodal,
    ``Seven.twoEdges,
    ``Seven.noTwoEdges,
    ``Seven.vertex_force,
    ``Seven.pair_vertices,
    ``Seven.unique_intersection,
    ``Seven.unique_hemisphere,
    ``Seven.Special.symm,
    ``Seven.Chart.sign_p,
    ``Seven.Chart.sign_z,
    ``Seven.Chart.sign_n,
    ``Seven.Chart.transpose,
    ``Seven.Chart.balanced,
    ``Seven.Chart.ortho,
    ``Seven.Chart.good,
    ``Seven.Chart.sparse,
    ``Seven.Chart.deficit,
    ``Seven.Chart.signs,
    ``Seven.Special.touches,
    ``Seven.Parity.table,
    ``Seven.Parity.tri,
    ``Seven.Parity.pair,
    ``Seven.Parity.turn,
    ``Seven.Parity.turn',
    ``Seven.Parity.cancel,
    ``Seven.Chart.verified,
    ``Seven.Chart.allS_iff,
    ``Seven.Chart.vec,
    ``Seven.Chart.allR_to,
    ``Seven.Chart.every_iff,
    ``Seven.Chart.some_iff,
    ``Seven.Chart.solve,
    ``Seven.Polar.split3,
    ``Seven.Polar.D.cap,
    ``Seven.Polar.D.step,
    ``Seven.Polar.D.disjoint_trace,
    ``Seven.Polar.D.left,
    ``Seven.Polar.D.right,
    ``Seven.Polar.common_last,
    ``Seven.Polar.dual_formula,
    ``Seven.Polar.trace_formula,
    ``Seven.Polar.D.projection,
    ``Seven.sector_mem,
    ``Seven.pole_mk,
    ``Seven.pole_aux,
    ``Seven.pole_locate,
    ``Seven.pole_anchor,
    ``Seven.Short.opposite,
    ``Seven.shiftCone,
    ``Seven.Short.reach,
    ``Seven.Short.hit,
    ``Seven.excluded,
    ``Seven.Short.outside,
    ``Seven.Short.avoid,
    ``Seven.Short.leRight,
    ``Seven.four_of_layout,
    ``Seven.four_of_incidence,
    ``Seven.optimal_angle_of_grid,
    ``Seven.equality_of_grid_and_charts,
    ``Seven.Parity.acc,
    ``Seven.Parity.GP.edges,
    ``Seven.Parity.shuffle,
    ``Seven.Parity.GP.rows,
    ``Seven.Parity.GP.bend,
    ``Seven.Parity.open_safe,
    ``Seven.Parity.Safe.apart,
    ``Seven.short_locate,
    ``Seven.unscale,
    ``Seven.Short.ends,
    ``Seven.Short.cone,
    ``Seven.Short.point,
    ``Seven.Short.inside,
    ``Seven.Short.mem,
    ``Seven.no_inside,
    ``Seven.PointOnly.cross,
    ``Seven.PointOnly.no_special,
    ``Seven.PointOnly.one_edge,
    ``Seven.PointOnly.one_vertex,
    ``Seven.PointOnly.shared,
    ``Seven.Trim.Site.symm,
    ``Seven.Trim.Slice.symm,
    ``Seven.Trim.site,
    ``Seven.Trim.plain,
    ``Seven.Trim.exit,
    ``Seven.Bar.gap,
    ``Seven.Bar.bounds,
    ``Seven.Short.wrap,
    ``Seven.short_out,
    ``Seven.cone_interior,
    ``Seven.hull_scale,
    ``Seven.inside_scale,
    ``Seven.normalized,
    ``Seven.triangle_interior,
    ``Seven.spherical_iff,
    ``Seven.hull_frame,
    ``Seven.to_sphere,
    ``Seven.Trim.Divides.symm,
    ``Seven.Trim.Divides.eq,
    ``Seven.Trim.Divides.rr,
    ``Seven.Trim.Divides.rb,
    ``Seven.Trim.Divides.br,
    ``Seven.Trim.Divides.bb,
    ``Seven.Trim.same,
    ``Seven.Polar.D.degenerate,
    ``Seven.Polar.D.separate,
    ``Seven.Polar.D.quadrant,
    ``Seven.Polar.D.contra,
    ``Seven.Polar.strict_endpoints,
    ``Seven.wedge_of,
    ``Seven.Wedge.mid_perp,
    ``Seven.Wedge.mid_sq,
    ``Seven.Wedge.mid_bound,
    ``Seven.Wedge.apart,
    ``Seven.Wedge.outside,
    ``Seven.Wedge.lagrange,
    ``Seven.sector_pos,
    ``Seven.covers,
    ``Seven.tiling,
    ``Seven.Polar.D.trace_decomp,
    ``Seven.Polar.D.trace_iff,
    ``Seven.Polar.D.range,
    ``Seven.Polar.D.polar_opposite,
    ``Seven.Polar.C.contact,
    ``Seven.Equi.row,
    ``Seven.Equi.range,
    ``Seven.Equi.angle,
    ``Seven.Equi.right,
    ``Seven.Equi.obtuse,
    ``Seven.Equi.rightFrame,
    ``Seven.inside_frame,
    ``Seven.positive_hull,
    ``Seven.tilt_parameter,
    ``Seven.Equi.inscribed,
    ``Seven.permute,
    ``Seven.first_two,
    ``Seven.asD,
    ``Seven.not_closed,
    ``Seven.asC,
    ``Seven.classify,
    ``Seven.arrangement_iff,
    ``Seven.angles_eq,
    ``Seven.lower_bound,
    ``Seven.first_of_grid,
    ``Seven.main_of_grid_and_charts,
    ``Seven.optimal_angle,
    ``Seven.optimal_attained,
    ``Seven.main_of_charts,
    ``Seven.hass_schlafly_5_12,
    ``Seven.optimal_structure,
    ``Seven.Eight.Trio.rot,
    ``Seven.Eight.Trio.flip,
    ``Seven.Eight.closedV,
    ``Seven.Eight.selfU,
    ``Seven.Eight.no_neg,
    ``Seven.Eight.boundary,
    ``Seven.Eight.two_edges,
    ``Seven.Eight.plus_closed,
    ``Seven.Eight.axis_sum,
    ``Seven.Eight.Trio.unique,
    ``Seven.Eight.Trio.hemisphere_unique,
    ``Seven.Eight.Fan.vertices,
    ``Seven.Eight.Fan.flip,
    ``Seven.Eight.Fan.rot,
    ``Seven.Eight.Fan.mem,
    ``Seven.Eight.frame_sep,
    ``Seven.Eight.ne_orth,
    ``Seven.Eight.fan_of,
    ``Seven.Eight.edge_pair,
    ``Seven.Eight.pair_shape,
    ``Seven.Eight.right_angle,
    ``Seven.Eight.continuous_circle,
    ``Seven.Eight.wheel_of,
    ``Seven.Eight.wheel_mem,
    ``Seven.Eight.wheel_sep,
    ``Seven.Eight.pole_gap,
    ``Seven.Eight.triple_pack,
    ``Seven.Eight.wheel_full,
    ``Seven.Eight.triple_order,
    ``Seven.Eight.circle_formula,
    ``Seven.Eight.Hinged.pack,
    ``Seven.Eight.Tilt.pack,
    ``Seven.Eight.Tilt.edge,
    ``Seven.Eight.tilt_of,
    ``Seven.Eight.classification,
    ``Seven.Eight.frame_eq,
    ``Seven.Eight.blade,
    ``Seven.Eight.spin,
    ``Seven.Eight.Ready.align,
    ``Seven.Eight.Ready.missing,
    ``Seven.Eight.Moving.rot,
    ``Seven.Eight.Moving.flip,
    ``Seven.Eight.start_shift,
    ``Seven.Eight.end_shift,
    ``Seven.Eight.gap_law,
    ``Seven.Eight.turn_law,
    ``Seven.Eight.row_move,
    ``Seven.Eight.polar_move,
    ``Seven.Eight.tracks_splice,
    ``Seven.Eight.prepend,
    ``Seven.Eight.tilt_move,
    ``Seven.Eight.deform_three,
    ``Seven.Eight.Rest.rot,
    ``Seven.Eight.Rest.outside,
    ``Seven.Eight.rest_exists,
    ``Seven.Eight.Cap.unit,
    ``Seven.Eight.Cap.south,
    ``Seven.Eight.Cap.trio,
    ``Seven.Eight.cap_of_contained,
    ``Seven.Eight.Cap.grid,
    ``Seven.Eight.Rest.pair,
    ``Seven.Eight.assemble,
    ``Seven.Eight.Rest.eval,
    ``Seven.Eight.replace_three,
    ``Seven.Eight.aligned_six,
    ``Seven.Eight.south_six,
    ``Seven.Eight.four_cover,
    ``Seven.Eight.completed,
    ``Seven.Eight.deform_cap,
    ``Seven.Eight.two_of_four,
    ``Seven.Eight.Cap.twice,
    ``Seven.Eight.Cap.meets,
    ``Seven.Eight.Cap.orth,
    ``Seven.Eight.grid_sign,
    ``Seven.Eight.Cap.sign,
    ``Seven.Eight.four_at,
    ``Seven.Eight.Slant.u,
    ``Seven.Eight.Slant.eqtr,
    ``Seven.Eight.Slant.np,
    ``Seven.Eight.Slant.notShared,
    ``Seven.Eight.Slant.only,
    ``Seven.Eight.Slant.switch,
    ``Seven.Eight.Slant.rigid_iff,
    ``Seven.Eight.last_three,
    ``Seven.Eight.miss_half,
    ``Seven.Eight.counter_model,
    ``Seven.Eight.example_exists,
    ``Seven.Eight.gap_equivalence,
    ``Seven.Eight.any_gaps,
    ``Seven.Eight.any_tilt,
    ``Seven.Eight.tilt_coordinates,
    ``Seven.Eight.arbitrary_replacement,
    ``Seven.Eight.realize,
    ``Seven.Eight.get_frames,
    ``Seven.Eight.cap_iff,
    ``Seven.Eight.opposite,
    ``Seven.Eight.strong_iff,
    ``Seven.Eight.rigidity_counterexample,
    ``Seven.Eight.both_unique,
    ``Seven.Eight.deformation,
    ``Seven.Eight.Slant.poles,
    ``Seven.Eight.switch_criterion,
    ``Seven.Eight.case_split,
    ``Seven.Eight.complete_classification,
    ``Seven.Eight.section_eight,
    ``Seven.Eight.full_result,
    ``Seven.Eight.north_alone,
    ``Seven.Eight.no_reorientation,
    ``Seven.Eight.deleted_south,
    ``Seven.Eight.axial_obstruction,
    ``Seven.Eight.exact_counter_model,
    ``Seven.Eight.gram,
    ``Seven.Eight.gram',
    ``Seven.Eight.rot_orth,
    ``Seven.Eight.rot_self,
    ``Seven.Eight.rot_vertex,
    ``Seven.Eight.rot_cont,
    ``Seven.Eight.rot_special,
    ``Seven.Eight.rotation_continuous,
    ``Seven.Eight.ordered_run,
    ``Seven.Eight.run_polar,
    ``Seven.Eight.latter_splice,
    ``Seven.Eight.OrderedRun.copy,
    ``Seven.Eight.run_tilt,
    ``Seven.Eight.select_run,
    ``Seven.Eight.timed_cap,
    ``Seven.Eight.rotations_exist,
    ``Seven.Eight.timed_motion,
    ``Seven.Eight.complete_result,
    ``Seven.Eight.Audit.fixed_label,
    ``Seven.Eight.Audit.unique_rotation,
    ``Seven.Eight.Audit.exact_starts,
    ``Seven.Eight.congr_refl,
    ``Seven.Eight.congr_symm,
    ``Seven.Eight.congr_trans,
    ``Seven.Eight.orbit_exact,
    ``Seven.Eight.orbit_continuous,
    ``Seven.Eight.match_frame,
    ``Seven.Eight.signed_order,
    ``Seven.Eight.bits_ne,
    ``Seven.Eight.enumerate_faces,
    ``Seven.Eight.bits_match,
    ``Seven.Eight.deleted_congruent,
    ``Seven.Eight.to_deleted,
    ``Seven.Eight.moduli_path_connected,
    ``Seven.Eight.rot_ext,
    ``Seven.Eight.follows,
    ``Seven.Eight.fan_action,
    ``Seven.Eight.together,
    ``Seven.Eight.tracks_final,
    ``Seven.Eight.ordered_sync,
    ``Seven.Eight.row_sync,
    ``Seven.Eight.relative_formula,
    ``Seven.Eight.shared_turn,
    ``Seven.Eight.synchronized_iff,
    ``Seven.Eight.unified_result]
  let env ← getEnv
  let (_, s) := ((names.forM Lean.CollectAxioms.collect).run env).run {}
  for n in s.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
      throwError "unexpected axiom {n}"
  logInfo m!"Audited {names.size} declared theorems, dependencies {s.axioms}"
